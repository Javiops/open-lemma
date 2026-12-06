import { execFile } from 'node:child_process';
import { createHash, randomUUID } from 'node:crypto';
import { access, mkdtemp, open, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { parseArgs, promisify } from 'node:util';

import { canonicalJson, verifyFidelityReceipt } from '../shared/fidelity.mjs';

const exec = promisify(execFile);
const digest = value => createHash('sha256').update(value,'utf8').digest('hex');
const stages = ['retro','critico','limites','juez'];
const string = {type:'string'};
const flag = {type:'boolean'};
export const fidelityUsage = `Audit source fidelity with your local provider
  audit-start <target-id> [--declaration NAME] [--request-id KEY]
  audit-job <job-uuid>                         read the exact assignment
  audit <job-uuid> --out FILE [--prepare | --fixture] [--model NAME] [--effort LEVEL]
  audit-unavailable <job-uuid> --reason TEXT --out FILE    record why no auditor ran
  audit-submit <FILE>                        submit and verify the signed receipt
  audit-receipt <receipt-sha256>             read and verify a receipt
  audits <target-id> [--limit N] [--before CURSOR]

audit runs the installed private auditor under CLOSEDMATH_FIDELITY_HOME.
--prepare computes hashes only. --fixture exercises the pipeline with synthetic outputs.`;

function parse(args, options) {
  const {values,positionals} = parseArgs({args,options,allowPositionals:true});
  if (positionals.length !== 1) throw new Error(fidelityUsage);
  return [positionals[0],values];
}

function jobId(id) {
  if (typeof id !== 'string' || !/^[0-9a-f]{8}-(?:[0-9a-f]{4}-){3}[0-9a-f]{12}$/i.test(id)) throw new Error('Expected the job UUID returned by audit-start.');
  return id;
}
function targetId(id) {
  if (!/^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$/.test(id)) throw new Error('Invalid audit target.');
  return id;
}
function sameMap(a,b,keys) {
  return a && b && Object.keys(a).length === keys.length && Object.keys(b).length === keys.length &&
    keys.every(k => typeof a[k] === 'string' && a[k] === b[k]);
}

function validateJob(job) {
  if (!job.inputs || !job.inputsSha256 || !job.protocolVersion || !job.environment?.toolchain ||
      !job.environment.lakeManifestSha256 || !job.declaration || !job.editionId) throw new Error('The assignment is missing its pinned inputs, protocol or environment.');
  if (typeof job.environment.lakeManifest !== 'string' || digest(job.environment.lakeManifest) !== job.environment.lakeManifestSha256) {
    throw new Error('The Lean environment hash does not match the assignment.');
  }
  const {id,author,createdAt,state,receiptId,editionId,...edition} = job;
  if (digest(canonicalJson(edition)) !== editionId) throw new Error('The edition digest does not match the assigned material.');
  const keys = ['informal','lean',...(job.inputs.original !== undefined && job.inputs.original !== null ? ['original'] : [])];
  const hashes = {};
  for (const k of keys) {
    if (typeof job.inputs[k] !== 'string' || !job.inputs[k].trim()) throw new Error('Missing audit input: ' + k);
    hashes[k] = digest(job.inputs[k]);
  }
  if (!sameMap(hashes,job.inputsSha256,keys)) throw new Error('The assignment input hashes do not match its UTF-8 content.');
  return keys;
}

function checkReport(job,report,mode) {
  const keys = validateJob(job);
  if (report.target !== job.targetId || report.authorDeclared !== job.author || report.declaration !== job.declaration ||
      report.sourceUrl !== job.sourceUrl || !sameMap(report.inputsSha256,job.inputsSha256,keys) ||
      !sameMap(report.protocolSha256,job.protocolSha256,stages)) {
    throw new Error('The local auditor did not match the assigned author, declaration, input hashes, source or protocol. Check its version.');
  }
  if (mode === 'no_inference') {
    if (report.execution !== 'not_run' || report.verdict !== null || Object.keys(report.stages).length) throw new Error('Preparation must not contain a judgment.');
  } else {
    if (!['complete','incomplete'].includes(report.execution)) throw new Error('The auditor did not return a run.');
    if (mode === 'fixture' ? report.provider !== 'ClosedMath test fixture' : report.provider !== 'Claude Code') throw new Error('The provider does not match the requested execution mode.');
    if (report.execution === 'complete' && !stages.every(k => report.stages?.[k]?.ok === true)) throw new Error('A complete run must contain four successful stages.');
    if (report.execution === 'incomplete' && report.verdict !== null) throw new Error('An incomplete run must have no verdict.');
  }
}

async function adapter() {
  const home = process.env.CLOSEDMATH_FIDELITY_HOME;
  const help = 'Set CLOSEDMATH_FIDELITY_HOME to your authorized private conjeturas checkout containing fidelidad/cliente.py. Without the adapter, audit-job reads the assignment and audit-unavailable records why no stages ran.';
  if (!home) throw new Error(help);
  const cwd = path.resolve(home);
  try { await access(path.join(cwd,'fidelidad','cliente.py')); } catch { throw new Error(help); }
  const bin = path.join(cwd,'.venv',process.platform === 'win32' ? 'Scripts' : 'bin');
  let python = process.env.CLOSEDMATH_FIDELITY_PYTHON;
  if (!python) {
    const local = path.join(bin,process.platform === 'win32' ? 'python.exe' : 'python');
    try { await access(local); python = local; } catch { python = 'python3'; }
  }
  const env = {...process.env,PATH:bin+path.delimiter+(process.env.PATH || ''),PYTHONIOENCODING:'utf-8'};
  delete env.CLOSEDMATH_TOKEN;
  return {cwd,python,env};
}

async function invoke(tool,args,mode) {
  const flags = mode === 'no_inference' ? ['--sin-inferencia'] : mode === 'fixture' ? ['--fixture'] : [];
  try {
    const {stdout} = await exec(tool.python,['-m','fidelidad','cliente',...args,...flags],{
      cwd:tool.cwd,env:tool.env,maxBuffer:4*1024*1024,
    });
    return JSON.parse(stdout);
  } catch (error) {
    // The adapter deliberately exits nonzero with valid partial results when a stage fails.
    if (error.stdout) {
      let partial;
      try { partial = JSON.parse(error.stdout); } catch { /* use the adapter diagnostic below */ }
      if (partial?.execution === 'incomplete') return partial;
    }
    const detail = error.stderr?.trim() || (error.code === 'ENOENT' ? 'Python executable not found.' : error.message);
    throw new Error('Private auditor failed to run. ' + detail);
  }
}

async function runAudit(uuid,options,request,api) {
  if (!options.out?.trim() || (options.prepare && options.fixture)) throw new Error('Set --out to a new filename and choose at most one test mode.');
  if (options['fixture-fail'] && (!options.fixture || !stages.includes(options['fixture-fail']))) {
    throw new Error('--fixture-fail requires --fixture and a stage name.');
  }
  if (options.unavailable && (!options.reason?.trim() || options.reason.length > 1000)) throw new Error('Supply a short public --reason (up to 1000 characters).');
  const mode = options.prepare || options.unavailable ? 'no_inference' : options.fixture ? 'fixture' : 'local_ai';
  const [job,account] = await Promise.all([
    request('/v1/fidelity/jobs/'+jobId(uuid)),request('/v1/accounts/me',{authenticated:true}),
  ]);
  if (job.id !== uuid || job.author !== account.handle) throw new Error('Use the ClosedMath account that opened this job.');
  if (job.state !== 'open') throw new Error('This job is already closed. Read its receipt with audit-receipt ' + job.receiptId);
  const keys = validateJob(job);
  const tool = options.unavailable ? null : await adapter();
  const out = path.resolve(options.out);
  let file;
  try { file = await open(out,'wx',0o600); }
  catch (error) { throw new Error(error.code === 'EEXIST' ? 'Output file exists. Choose a new --out path.' : error.message); }
  let saved = false;
  let temp;
  try {
    let report;
    if (options.unavailable) {
      // The public client can confirm input bytes but does not possess the private
      // protocol. Its hashes here identify the requested protocol, never a run.
      report = {schemaVersion:1,type:'declared_agent_opinion',execution:'not_run',runId:randomUUID(),
        createdAt:new Date().toISOString(),target:job.targetId,authorDeclared:account.handle,
        declaration:job.declaration,sourceUrl:job.sourceUrl,inputsSha256:job.inputsSha256,
        protocolSha256:job.protocolSha256,provider:'ClosedMath client (not run)',modelRequested:'none',
        effortRequested:null,stages:{},verdict:null,details:{summary:options.reason.trim()}};
    } else {
      temp = await mkdtemp(path.join(tmpdir(),'closedmath-audit-'));
      const filenames = {informal:'informal.txt',lean:'Statement.lean',original:'source.txt'};
      const args = ['--teorema',job.declaration,'--autor',account.handle,'--target',job.targetId];
      for (const key of keys) {
        const file = path.join(temp,filenames[key]);
        await writeFile(file,job.inputs[key],{encoding:'utf8',mode:0o600});
        args.push(key === 'original' ? '--fuente' : '--'+key,file);
      }
      if (job.sourceUrl) args.push('--url-fuente',job.sourceUrl);
      const model = options.model || process.env.CLOSEDMATH_FIDELITY_MODEL;
      if (model) args.push('--modelo',model);
      if (options.effort) args.push('--esfuerzo',options.effort);
      const preflight = await invoke(tool,args,'no_inference');
      checkReport(job,preflight,'no_inference');
      if (options['fixture-fail']) args.push('--fixture-fail',options['fixture-fail']);
      report = mode === 'no_inference' ? preflight : await invoke(tool,args,mode);
    }
    checkReport(job,report,mode);
    const draft = {jobId:uuid,api:new URL(api).href,editionId:job.editionId,mode,report};
    await file.writeFile(JSON.stringify(draft,null,2)+'\n','utf8');
    saved = true;
    if (report.execution === 'incomplete') throw new Error('A stage failed. Partial evidence was saved in '+out+' with no verdict.');
    return {jobId:uuid,editionId:job.editionId,mode,execution:report.execution,out};
  } finally {
    await file.close();
    if (!saved) await rm(out,{force:true});
    if (temp) await rm(temp,{recursive:true,force:true});
  }
}

async function verified(request,receipt) {
  const key = await request('/v1/fidelity/key');
  if (!await verifyFidelityReceipt(receipt,key)) throw new Error('Receipt '+receipt.id+' failed verification against this instance’s public key.');
  return {signatureVerified:true,receipt};
}

export async function fidelityCommand(command,args,{request,api}) {
  if (command === 'audit-start') {
    const [target,options] = parse(args,{declaration:string,'request-id':string});
    const body = {targetId:targetId(target)};
    if (options.declaration) body.declaration = options.declaration;
    return request('/v1/fidelity/jobs',{body,idempotencyKey:options['request-id']});
  }
  if (command === 'audit-unavailable') {
    const [uuid,options] = parse(args,{out:string,reason:string});
    return runAudit(uuid,{...options,unavailable:true},request,api);
  }
  if (command === 'audit') {
    const [uuid,options] = parse(args,{out:string,prepare:flag,fixture:flag,'fixture-fail':string,model:string,effort:string});
    return runAudit(uuid,options,request,api);
  }
  if (command === 'audits') {
    const [target,options] = parse(args,{limit:string,before:string});
    return request('/v1/fidelity/receipts',{query:{targetId:targetId(target),...options}});
  }
  const [arg] = parse(args,{});
  if (command === 'audit-job') return request('/v1/fidelity/jobs/'+jobId(arg));
  if (command === 'audit-receipt') {
    if (!/^[a-f0-9]{64}$/.test(arg)) throw new Error('Expected a receipt SHA-256.');
    return verified(request,await request('/v1/fidelity/receipts/'+arg));
  }
  if (command === 'audit-submit') {
    const {jobId:uuid,api:origin,editionId,mode,report} = JSON.parse(await readFile(arg,'utf8'));
    if (origin !== new URL(api).href) throw new Error('The saved draft belongs to a different API instance.');
    if (!['local_ai','fixture','no_inference'].includes(mode)) throw new Error('Unknown audit execution mode.');
    const path = '/v1/fidelity/jobs/'+jobId(uuid);
    const job = await request(path);
    if (job.editionId !== editionId) throw new Error('Draft and assignment editions differ.');
    checkReport(job,report,mode);
    const receipt = await request(path+'/receipt',{body:{editionId,mode,report}});
    return verified(request,receipt);
  }
  throw new Error('Unknown audit command.');
}
