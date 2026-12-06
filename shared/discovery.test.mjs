import test from 'node:test';
import assert from 'node:assert/strict';
import {signals,compareSignals} from './discovery.mjs';

test('grammatical and Lean tactic words alone cannot suggest a mathematical application',()=>{
  const question={id:'q',problemId:'q',role:'question',...signals('For the question, have this and do not assume it.')};
  const result={id:'r',problemId:'r',role:'result',...signals('theorem solution : True := by trivial; for the result')};
  assert.equal(compareSignals(question,result),null);
  assert.ok(!question.terms.includes('for'));
  assert.ok(!result.terms.includes('trivial'));
});

test('specific shared terms retrieve an explained suggestion, independent of result status',()=>{
  const q={id:'q',problemId:'q',role:'question',...signals('Helical packing boundary invariant')};
  const r={id:'r',problemId:'r',role:'result',status:'checked',...signals('Helical packing on a torus')};
  const hit=compareSignals(q,r);
  assert.ok(hit);
  assert.deepEqual(hit.reasons,[{kind:'terms',values:['helical','packing']}]);
  assert.equal(hit.status,undefined);
});
