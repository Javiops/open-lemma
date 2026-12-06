import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdtemp, writeFile, rm } from 'node:fs/promises';
import { spawnSync } from 'node:child_process';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { matchingCommand, rankCandidates } from './matching.mjs';

const version = 'a'.repeat(64);
const question = {id:'q',role:'question',version,title:'Torus boundary packing',problemId:'q'};
const result = {id:'r',role:'result',version,title:'Sharp torus packing bound',problemId:'other'};
const unrelated = {id:'unrelated',role:'result',version,title:'Almost prime triples',problemId:'third'};

test('local ranking recommends the same oriented, versioned pair in both directions', () => {
  const [a] = rankCandidates(question,[unrelated,result]);
  const [b] = rankCandidates(result,[question]);
  assert.deepEqual(a.proposal,b.proposal);
  assert.deepEqual(a.reasons,[{kind:'terms',values:['packing','torus']}]);
  assert.equal(a.proposal.questionVersion,version);
  assert.equal(a.proposal.resultVersion,version);
  assert.equal(a.proposal.resultId,result.id);
  assert.equal(a.proposal.method,'local.overlap.v2');
  assert.equal(rankCandidates(question,[unrelated,{...result,problemId:'q'}]).length,0);
});

test('symbol-only noise has no match and explicit references and shared graph neighbors are explained', () => {
  const q = {...question,symbols:['π'],title:'Problem',references:['arxiv:1234'],neighbors:['lemma-id']};
  const r = {...result,symbols:['π'],title:'Result'};
  assert.deepEqual(rankCandidates(q,[r]),[]);
  const [hit] = rankCandidates(q,[{...r,references:['arxiv:1234'],neighbors:['lemma-id']}]);
  assert.deepEqual(hit.reasons.map(r=>r.kind),['references','neighbors','symbols']);
});

test('shortlist combines static and paginated community inventory, then publishes precisely the saved proposal',async t=>{
  const dir = await mkdtemp(path.join(tmpdir(),'closedmath-match-')); t.after(()=>rm(dir,{recursive:true,force:true}));
  const calls = [];
  const request = async (path,options={})=>{
    calls.push({path,options});
    if (path === '/v1/match-entities/q') return question;
    if (path === '/api/discovery/manifest.json') return {version,entities:['/api/discovery/a.json'],results:'/api/discovery/r.json'};
    if (path === '/api/discovery/r.json') return [result];
    if (path === '/v1/match-entities' && !options.query.before) return {items:[unrelated],nextCursor:17};
    if (path === '/v1/match-entities' && options.query.before === 17) return {items:[],nextCursor:null};
    if (path === '/v1/matches' && options.body) return {status:'proposed',id:'pair-id'};
    throw new Error('Unexpected request '+path);
  };
  const ctx = {site:'http://localhost:4173',request};
  const saved = await matchingCommand('match-suggest',['q'],ctx);
  assert.equal(saved.coverage.communityPages,2);
  assert.equal(saved.coverage.oppositeRoleCount,2);
  assert.equal(saved.items[0].candidate.id,result.id);
  const filename=path.join(dir,'shortlist.json');
  await writeFile(filename,JSON.stringify(saved));
  await assert.rejects(matchingCommand('match-submit',[filename],ctx),/--pick/);
  const record=await matchingCommand('match-submit',[filename,'--pick','1'],ctx);
  assert.equal(record.status,'proposed');
  assert.deepEqual(calls.at(-1).options.body,saved.items[0].proposal);
  assert.ok(calls.every(call=>call.path!=='/api/discovery/a.json'));
  await writeFile(filename,JSON.stringify({...saved.items[0].proposal,resultVersion:'stale'}));
  await assert.rejects(matchingCommand('match-submit',[filename],ctx),/SHA-256/);
});

const hasPinnedLean = String(spawnSync('lean',['--version']).stdout).includes('4.37.0-rc1');
test('the compiled Lean declaration supplies a direct body reference and rejects an unrelated constant', {skip:!hasPinnedLean}, async()=>{
  const args = ['q','r','--subject','result','--module','Init.Data.Nat.Basic','--declaration','Nat.add_one_mul','--reference'];
  const ctx = {request:async key=>key.endsWith('/q') ? question : result};
  const draft = await matchingCommand('match-lean',[...args,'Nat.succ_mul'],ctx);
  assert.ok(draft.report.valueRefs.includes('Nat.succ_mul'));
  assert.ok(!draft.report.typeRefs.includes('Nat.succ_mul'));
  assert.equal(draft.proposal.reference,'Nat.succ_mul');
  assert.match(draft.proposal.reason,/body of Nat.add_one_mul/);
  assert.ok(Object.values(draft.report.artifacts).every(x=>/^[a-f0-9]{64}$/.test(x)));
  await assert.rejects(matchingCommand('match-lean',[...args,'Nat.factorial'],ctx),/absent/);
});

test('free-text search supports a single term, a symbol, an assumption and a neighbor without creating a proposal',async()=>{
  const entry={...result,summary:'Assume the modulus is prime, then the bound holds.',symbols:['∣'],neighbors:['n-1']};
  const ctx={site:'http://localhost:4173',request:async path=>{
    if(path==='/api/discovery/manifest.json') return {version,entities:[],results:'/api/discovery/results.json'};
    if(path==='/api/discovery/results.json') return [entry];
    if(path==='/v1/match-entities') return {items:[],nextCursor:null};
    throw new Error('Unexpected public lookup.');
  }};
  for(const [args,kind] of [[['sharp'],'terms'],[['--symbol','∣'],'symbols'],[['--hypothesis','prime modulus'],'hypotheses'],[['--neighbor','n-1'],'neighbors']]){
    const response=await matchingCommand('search',args,ctx);
    assert.equal(response.items.length,1);
    assert.ok(response.items[0].reasons.some(r=>r.kind===kind));
    assert.equal(response.items[0].proposal,undefined);
  }
  await assert.rejects(matchingCommand('search',[],ctx),/Supply search text/);
});
