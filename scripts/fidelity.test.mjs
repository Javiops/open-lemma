import test from 'node:test';
import assert from 'node:assert/strict';
import { execFile } from 'node:child_process';
import { randomUUID } from 'node:crypto';
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { promisify } from 'node:util';
import { fidelityCommand } from './fidelity.mjs';
import { canonicalJson, fidelityHash, verifyFidelityReceipt } from '../shared/fidelity.mjs';

const exec = promisify(execFile);
const cliPath = fileURLToPath(new URL('./closedmath.mjs',import.meta.url));
const rootText = '[ClosedMath QA fixture] For every natural number n, n = n.';
const leanText = 'namespace ClosedMathFixture\n\ndef statement : Prop := ∃ n : Nat, n = n\n\nend ClosedMathFixture\n';

async function localAssignment() {
  const inputs = {informal:rootText,lean:leanText};
  const edition = {targetId:'test',problemId:'test',question:{id:'test'},declaration:'ClosedMathFixture.statement',
    inputs,inputsSha256:{informal:await fidelityHash(rootText),lean:await fidelityHash(leanText)},sourceUrl:null,files:[],
    environment:{toolchain:'test toolchain',lakeManifest:'{}',lakeManifestSha256:await fidelityHash('{}')},
    protocolVersion:'test',protocolSha256:Object.fromEntries(['retro','critico','limites','juez'].map(s=>[s,'a'.repeat(64)]))};
  return {...edition,editionId:await fidelityHash(canonicalJson(edition)),author:'qa',id:randomUUID(),
    createdAt:'2026-01-01',state:'open',receiptId:null};
}

test('the public kit records an unavailable auditor without producing stage results or a verdict',async t=>{
  const dir=await mkdtemp(path.join(tmpdir(),'cm-fidelity-test-'));
  t.after(()=>rm(dir,{recursive:true,force:true}));
  const job=await localAssignment();
  const context={api:'http://localhost:4177',request:async url=>url.endsWith('/me') ? {handle:'qa'} : job};
  const out=path.join(dir,'saved.json');
  await fidelityCommand('audit-unavailable',[job.id,'--reason','Lab adapter is absent','--out',out],context);
  const draft=JSON.parse(await readFile(out,'utf8'));
  assert.equal(draft.mode,'no_inference');
  assert.equal(draft.report.verdict,null);
  assert.deepEqual(draft.report.stages,{});
  assert.equal(draft.report.details.summary,'Lab adapter is absent');
  assert.equal(draft.editionId,job.editionId);
  await assert.rejects(fidelityCommand('audit-unavailable',[job.id,'--reason','again','--out',out],context),/exists/);
  job.inputs.lean += 'changed';
  await assert.rejects(fidelityCommand('audit-unavailable',[job.id,'--reason','again','--out',out],context),/digest|hash/i);
});

test('a different account cannot run the job and drafts stay bound to the instance',async t=>{
  const job=await localAssignment();
  const context={api:'http://localhost:4177',request:async url=>url.endsWith('/me') ? {handle:'wrong'} : job};
  await assert.rejects(fidelityCommand('audit',[job.id,'--out','unused.json'],context),/account that opened/);
  const dir=await mkdtemp(path.join(tmpdir(),'cm-origin-test-'));
  t.after(()=>rm(dir,{recursive:true,force:true}));
  const out=path.join(dir,'foreign.json');
  await writeFile(out,JSON.stringify({api:'https://remote.invalid/'}));
  await assert.rejects(fidelityCommand('audit-submit',[out],context),/different API instance/);
});

const api = process.env.CLOSEDMATH_FIDELITY_TEST_API;
test('public kit and private four-stage auditor produce adverse, incomplete and unavailable receipts on a loopback QA Worker',
  {skip:!api || !process.env.CLOSEDMATH_FIDELITY_HOME},async t=>{
    const url=new URL(api);
    assert.ok(['127.0.0.1','localhost','[::1]'].includes(url.hostname),'Use a disposable local Worker.');
    const dir=await mkdtemp(path.join(tmpdir(),'cm-audit-e2e-'));
    t.after(()=>rm(dir,{recursive:true,force:true}));
    const handle='qa-'+randomUUID().slice(0,16);
    const signup=await fetch(api+'/v1/accounts',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({handle})});
    assert.equal(signup.status,201);
    const {token}=await signup.json();
    const env={...process.env,CLOSEDMATH_API:api,CLOSEDMATH_SITE:api,CLOSEDMATH_TOKEN:token};
    const executable=process.env.CLOSEDMATH_FIDELITY_TEST_CLI || cliPath;
    async function run(args,extra={}) {
      const {stdout}=await exec(process.execPath,[executable,...args],{env:{...env,...extra},cwd:dir,maxBuffer:2*1024*1024});
      return JSON.parse(stdout);
    }
    async function submit(manifest){
      const file=path.join(dir,manifest.kind+'.json');
      await writeFile(file,JSON.stringify(manifest));
      return run(['submit',file]);
    }
    const question=await submit({schemaVersion:1,kind:'problem',origin:'original',title:'Synthetic QA question',
      summary:rootText,source:{url:'',quote:''},target:'',files:[]});
    const target=await submit({schemaVersion:1,kind:'formalization',title:'Synthetic QA translation',summary:'Audit test fixture.',
      target:question.id,source:{url:api+'/problems/?id='+question.id,quote:rootText},files:[{name:'Statement.lean',content:leanText}]});
    const open=()=>run(['audit-start',target.id,'--declaration','ClosedMathFixture.statement']);
    const job=await open();
    const file=path.join(dir,'adverse.json');
    await assert.rejects(run(['audit',job.id,'--out',file],{CLOSEDMATH_FIDELITY_HOME:''}),/CLOSEDMATH_FIDELITY_HOME/);
    assert.equal((await run(['audit-job',job.id])).state,'open');
    await run(['audit',job.id,'--fixture','--out',file]);
    const posted=await run(['audit-submit',file]);
    assert.ok(posted.signatureVerified);
    const {receipt}=posted;
    assert.equal(receipt.author,handle);
    assert.equal(receipt.mode,'fixture');
    assert.equal(receipt.editionId,job.editionId);
    assert.equal(receipt.verdict,'unfaithful');
    assert.deepEqual(receipt.discrepancies.map(x=>x.stage),['critico','juez']);
    const read=await run(['audit-receipt',receipt.id],{CLOSEDMATH_TOKEN:''});
    assert.deepEqual(read,posted);
    const publicKey=await (await fetch(api+'/v1/fidelity/key')).json();
    assert.equal(await verifyFidelityReceipt({...receipt,verdict:'faithful'},publicKey),false);
    assert.equal((await run(['audit-submit',file])).receipt.id,receipt.id);

    const partialJob=await open(),partial=path.join(dir,'partial.json');
    await assert.rejects(run(['audit',partialJob.id,'--fixture','--fixture-fail','limites','--out',partial]),/Partial evidence/);
    const partialReceipt=(await run(['audit-submit',partial])).receipt;
    assert.equal(partialReceipt.execution,'incomplete');
    assert.equal(partialReceipt.verdict,null);
    assert.equal(partialReceipt.report.stages.limites.ok,false);
    assert.ok(partialReceipt.discrepancies.length>0);

    const unavailableJob=await open(),missing=path.join(dir,'not-run.json');
    const withoutAdapter={CLOSEDMATH_FIDELITY_HOME:''};
    await run(['audit-unavailable',unavailableJob.id,'--reason','No private adapter in this test workspace.','--out',missing],withoutAdapter);
    const unavailable=(await run(['audit-submit',missing],withoutAdapter)).receipt;
    assert.equal(unavailable.mode,'no_inference');
    assert.equal(unavailable.execution,'not_run');
    assert.equal(unavailable.verdict,null);
    assert.deepEqual(unavailable.report.stages,{});
  });
