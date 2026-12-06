import test from 'node:test';
import assert from 'node:assert/strict';
import {DatabaseSync} from 'node:sqlite';
import {Accounts, accountRoute} from '../src/accounts.mjs';
import {Contributions, contributionRoute, hashText} from '../src/contributions.mjs';

function fixture(t) {
  const db=new DatabaseSync(':memory:');t.after(()=>db.close());
  const storage={sql:{exec:(query,...values)=>db.prepare(query).all(...values)},transactionSync(fn){
    db.exec('BEGIN');try{const result=fn();db.exec('COMMIT');return result;}catch(e){db.exec('ROLLBACK');throw e;}
  }};
  const submissions=new Contributions(storage,()=>null),accounts=new Accounts(storage);
  const desk={accountOwner:hash=>accounts.owner(hash),registerAccount:(...args)=>accounts.create(...args),rotateAccount:(...args)=>accounts.rotate(...args),
    submitContribution:(...args)=>submissions.submit(...args),getContribution:id=>submissions.get(id)};
  const env={CONTRIBUTION_TOKENS:JSON.stringify({legacy:'existing-key'})};
  const json=(data,status=200)=>({data,status});
  const call=async(path='/v1/accounts',body,token)=>{
    const headers={'Content-Type':'application/json'};if(token)headers.Authorization='Bearer '+token;
    const request=new Request('https://worker.example'+path,{method:body===undefined?'GET':'POST',headers,body:JSON.stringify(body)});
    return path.startsWith('/v1/accounts')?accountRoute(request,env,desk,path,json):contributionRoute(request,env,desk,path,json);
  };
  return {call,db};
}

test('self-service registration, identity, immutable attribution and rotation invalidate the previous key',async t=>{
  const {call,db}=fixture(t);
  const a=await call('/v1/accounts',{handle:'alice'});
  assert.equal(a.status,201);assert.match(a.data.token,/^cm_[a-f0-9]{64}$/);
  assert.deepEqual((await call('/v1/accounts/me',undefined,a.data.token)).data,{handle:'alice'});
  assert.equal((await call('/v1/accounts/me')).status,401);
  assert.equal((await call('/v1/accounts',{handle:'alice'})).status,409);
  const manifest={schemaVersion:1,kind:'problem',origin:'original',title:'Original question',summary:'Is this true?',target:'',source:{url:'',quote:''},files:[]};
  const submitted=await call('/v1/contributions',manifest,a.data.token);
  assert.equal(submitted.status,201);assert.equal(submitted.data.author,'alice');
  const rotated=await call('/v1/accounts/rotate',{},a.data.token);
  assert.equal(rotated.status,200);assert.equal(rotated.data.handle,'alice');assert.notEqual(rotated.data.token,a.data.token);
  assert.equal((await call('/v1/accounts/me',undefined,a.data.token)).status,401);
  assert.equal((await call('/v1/accounts/rotate',{},a.data.token)).status,401);
  assert.equal((await call('/v1/contributions',manifest,a.data.token)).status,401);
  assert.equal((await call('/v1/accounts/me',undefined,rotated.data.token)).data.handle,'alice');
  assert.equal((await call('/v1/contributions/'+submitted.data.id)).data.author,'alice');
  const row=db.prepare('SELECT * FROM accounts').get();
  assert.equal(row.tokenHash,await hashText(rotated.data.token));assert.ok(!JSON.stringify(row).includes(rotated.data.token));
});

test('reserved, historical and malformed handles cannot claim previous identities; existing keys survive',async t=>{
  const {call,db}=fixture(t);
  for(const handle of ['admin','moderator','closedmath','legacy'])assert.equal((await call('/v1/accounts',{handle})).status,409);
  for(const body of [{handle:'A bad name'},{handle:'ab'},{handle:'1abc'},{handle:'okay',token:'client-key'},null,[]])assert.equal((await call('/v1/accounts',body)).status,422);
  const manifest={schemaVersion:1,kind:'problem',origin:'original',title:'Legacy',summary:'Legacy question',target:'',source:{url:'',quote:''},files:[]};
  const legacy=await call('/v1/contributions',manifest,'existing-key');assert.equal(legacy.status,201);
  db.prepare("UPDATE contributions SET author='historical' WHERE id=?").run(legacy.data.id);
  assert.equal((await call('/v1/accounts',{handle:'historical'})).status,409);
  assert.equal((await call('/v1/accounts/me',undefined,'existing-key')).data.handle,'legacy');
  assert.equal((await call('/v1/accounts/rotate',{},'existing-key')).status,401);
  assert.equal((await call('/v1/accounts/me',undefined,'existing-key')).data.handle,'legacy');
});

test('registration quota is enforced without counting rejected duplicates',async t=>{
  const {call}=fixture(t);
  for(let i=0;i<20;i++)assert.equal((await call('/v1/accounts',{handle:'person'+i})).status,201);
  assert.equal((await call('/v1/accounts',{handle:'person20'})).status,429);
});
