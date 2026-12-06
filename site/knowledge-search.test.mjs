import test from 'node:test';
import assert from 'node:assert/strict';
import { once } from 'node:events';
import { createServer } from 'node:http';
import { gzipSync } from 'node:zlib';
import { searchKnowledge, graphReturnHref, loadCatalogSearchMetadata } from './src/knowledge-search.js';

test('global search ranks exact IDs and names, preserves pagination and demotes generated lemmas',async t=>{
  const hash='e'.repeat(64);
  const items = [
    {id:'lean-'+'a'.repeat(64),qualifiedName:'_private.Pair.0.Nat.pair._proof_1',kind:'theorem'},
    {id:'lean-'+'b'.repeat(64),qualifiedName:'Nat.pair',kind:'definition'},
  ];
  const question={id:'2606.12880-04',title:'Test catalog paper',area:'Logic'};
  const source={papers:[['Álvaro',[ [question.id,'','An independent set in a torus',''] ]]],
    results:[{id:'catalog-result-'+question.id,problemId:question.id,kind:'proof',title:'Boundary bound',summary:'A bound on the boundary.'}]};
  const calls=[];
  const server=createServer((req,res)=>{
    const u=new URL(req.url,'http://localhost');calls.push(u);
    if(u.pathname==='/data/graph-search.json.gz') {res.end(gzipSync(JSON.stringify(source)));return;}
    res.setHeader('content-type','application/json');
    const page=(rows,cursor=null)=>({items:rows,nextCursor:cursor});
    const receipt={id:hash,title:'Boundary note',kind:'comment',author:'researcher',summary:'An open torus boundary condition'};
    if(u.pathname==='/v1/library')res.end(JSON.stringify({snapshot:'pinned',...page(items)}));
    else if(u.pathname==='/v1/contributions/'+hash)res.end(JSON.stringify(receipt));
    else if(u.pathname==='/v1/contributions')res.end(JSON.stringify(
      u.searchParams.get('q')==='boundary' && !u.searchParams.get('before') ? page([receipt],10) : page([])
    ));
    else {res.statusCode=404;res.end('{}');}
  });
  server.listen(0,'127.0.0.1');await once(server,'listening');
  t.after(()=>new Promise(resolve=>server.close(resolve)));
  const site='http://127.0.0.1:'+server.address().port+'/';
  const options={site,api:new URL('v1',site),catalog:new Map([[question.id,question]])};
  for(const [term,id] of [['pair',items[1].id],[items[0].qualifiedName,items[0].id],['alvaro',question.id],
      ['A2606_12880_04',question.id],['catalog-result-'+question.id,'catalog-result-'+question.id],[hash,hash]]){
    assert.equal((await searchKnowledge(term,options)).items[0].id,id,term);
  }
  const first=await searchKnowledge('torus boundary',{...options,domain:'community'});
  assert.equal(first.items[0].id,hash);
  assert.ok(first.cursor);
  const next=await searchKnowledge('torus boundary',{...options,domain:'community',cursor:first.cursor});
  assert.equal(next.items.length,1);
  assert.equal(next.cursor,null);
  assert.ok(calls.some(u=>u.searchParams.get('before')==='10'));
  assert.equal((await loadCatalogSearchMetadata(site)).questions.get(question.id).authors,'Álvaro');
  assert.equal(calls.filter(u=>u.pathname.endsWith('.gz')).length,1);
  const back=new URL(graphReturnHref(question.id,new URLSearchParams({q:'torus boundary',domain:'catalog'})),site);
  assert.equal(back.searchParams.get('q'),'torus boundary');
  assert.equal(back.searchParams.get('id'),question.id);
  assert.equal(back.searchParams.get('domain'),'catalog');
});
