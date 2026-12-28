// Browser test for the standalone file. The reader itself needs no dependencies.
"use strict";
const {chromium}=require('playwright');
const {pathToFileURL,fileURLToPath}=require('node:url');
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const root=path.resolve(__dirname,'..');
const load=f=>fs.readFileSync(path.join(root,'evidence',f),'utf8').trim().replace(/^\uFEFF/,'');
const csv=f=>load(f).split(/\r?\n/).slice(1).map(row=>row.split(',').map(Number));
const threshold=JSON.parse(load('shift-threshold.json'));
const certificate=JSON.parse(load('shift-certificate.json'));
const truth=csv('shift-counts.csv'),raw=csv('shift-raw.csv');
(async()=>{
 const b=await chromium.launch({
  ...(process.env.BROWSER_BIN?{executablePath:process.env.BROWSER_BIN}:{}),
  headless:true,args:['--disable-background-networking','--disable-component-update','--no-first-run']
 });
 const errors=[],requests=[];
 try{
  const p=await b.newPage({locale:'zh-CN',offline:true,viewport:{width:1370,height:1000}});
  p.setDefaultTimeout(15000);
  p.on('pageerror',e=>errors.push(e.message));
  p.on('console',m=>{if(m.type()==='error')errors.push(m.text())});
  p.on('request',r=>{if(!r.url().startsWith('file:'))requests.push(r.url())});
  await p.goto(pathToFileURL(path.join(root,'shift.html')).href);
  const protocol=new URL(p.url()).protocol;
  assert.equal(protocol,'file:');
  const links=await p.locator('a').evaluateAll(es=>[...new Set(es.map(e=>e.href))]);
  for(const u of links){
   assert.equal(new URL(u).protocol,'file:');
   assert(fs.statSync(fileURLToPath(u)).isFile());
  }
  const at=id=>p.locator('#'+id),click=id=>at(id).click(),text=id=>at(id).textContent();
  const input=(id,value)=>at(id).fill(String(value)),select=(id,v)=>at(id).selectOption(String(v));
  const fill=async obj=>{for(const [k,v] of Object.entries(obj))await input(k,v)};
  const result=async(id,x)=>assert.equal(await text(id),String(x),id);
  const sample=i=>p.locator('#samples button').nth(i).click();
  const fit=async()=>assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),
   'horizontal overflow at '+p.viewportSize().width+' px');
  const probe=async(t,y)=>{
   await result('genT','T = '+t.join(' '));await result('genY','Y = '+y.join(' '));await result('genScore','-1');
  };
  await result('calcTitle','宽度 6 · 3 轻 3 重');
  await result('scoreLine','45 − 40 − 6 = -1');
  await result('resultTag','首次新增');
  await result('raw','1');await result('compact','1');await result('earliest','1');
  assert.match(await text('countLine'),/65 \+ 1 = 66/);
  assert.equal(await p.locator('#matrixA tbody tr').count(),6);
  assert.equal(await p.locator('#matrixG tbody tr').count(),4);
  assert.deepEqual(await p.locator('#wordRows tbody tr td:last-child').allTextContents(),['31','59','62','111','123','125']);
  await p.locator('#track [data-j="1"]').click();
  await result('compact','64');await result('scoreLine','-18 − 40 − 6 = -64');
  assert.equal(await at('light').inputValue(),'2 4 6');
  await click('undoCut');await result('resultTag','首次新增');
  const samples=['首次新增','非单位解','首次新增','本次新增','继承旧解','初始单位解'];
  for(const [i,label] of samples.entries()){
   await sample(i);await result('resultTag',label);await result('earliest',[1,1,1,2,0,0][i]);
   if(i===3)assert.equal(await p.locator('#matrixG tbody tr').count(),7);
  }
  await fill({light:'6，1、4',heavy:'5,6 3',offset:1});
  assert(await at('calcResults').isHidden());await at('heavy').press('Enter');
  await result('raw',1);assert.equal(await at('light').inputValue(),'1 4 6');
  const bad=[['1 1','2',1],['0','1',1],['','',1],['a','1',1],['','3',1],['3','1',1],['1','1',6],
             ['1','1',-1],['1','1','1.5'],['1 2 3 4 5 6 7 8 9 10 11 12 13 14','1',1]];
  for(const [light,heavy,offset] of bad){
   await fill({light,heavy,offset});await click('apply');
   assert((await text('calcWarn')).length>0);assert(await at('calcResults').isHidden());
  }
  await fill({light:'',heavy:1,offset:0});await click('apply');await result('raw',1);
  assert.match(await text('wordRows'),/ε/);
  await fill({light:1,heavy:2,offset:1});await click('apply');await result('compact',2);
  await fill({light:'',heavy:'1 2 3',offset:1});await click('apply');await result('resultTag','继承旧解');
  await fill({light:'1 2',heavy:'1 2',offset:1});await click('apply');await result('resultTag','奇异矩阵');
  const scan=await p.evaluate(()=>{
   function* subsets(n,k,b=1,prefix=[]){
    if(!k){yield prefix;return}
    for(let i=b;i<=n-k+1;i++)yield* subsets(n,k-1,i+1,prefix.concat(i));
   }
   const rows=[];
   for(let n=1;n<=7;n++)for(let h=1;h<=n;h++)for(let m=0;m<=Math.min(2,8-n);m++){
    let sets=0,nonzero=0,units=0,added=0;
    for(const e of subsets(n+m-1,n-h))for(const y of subsets(n+m,h)){
     const a=compare(n,m,e,y);
     if(a.d*a.d!==a.g*a.g)throw Error('unequal determinants');
     sets++;nonzero+=Number(a.d!==0n);
     if(a.d*a.d===1n){
      units++;if(a.fresh)added++;
      if((m===1&&a.fresh)!==a.full)throw Error('interlacing test');
      if(a.fresh!==a.ws.some(w=>w.endsWith('0'))&&m)throw Error('word boundary');
     }
    }
    rows.push([n,h,n-h,m,sets,nonzero,units,added]);
   }
   return rows;
  });
  assert.deepEqual(scan,raw.filter(([n,h,q,m])=>n<=7&&m<=2&&n+m<=8));
  const witnesses=JSON.parse(load('shift-raw.json'));
  for(const w of witnesses){
   await fill({light:w.light.join(' '),heavy:w.heavy.join(' '),offset:w.m});
   await click('apply');await result('compact',1);await result('earliest',w.m);
   assert.deepEqual(await p.locator('#wordRows tbody tr td:last-child').allTextContents(),w.words.map(String));
  }
  await sample(0);
  await click('openGen');await result('genN','2,309');await result('genBound','2');
  assert(await at('doRaw').isHidden());await probe(...threshold.four[0]);
  await click('nextKey');await probe(...threshold.four[1]);assert(await at('nextKey').isDisabled());
  await click('prevKey');await probe(...threshold.four[0]);assert(await at('prevKey').isDisabled());
  await select('fourN',41);await probe([5,6,35,41],[6,24,41,42]);
  await p.locator('#termsDetail summary').click();await p.waitForSelector('#termRows tbody tr');
  assert.equal(await p.locator('#termRows tbody tr').count(),4);
  await at('doRaw').locator('..').locator('summary').click();
  const direct=async()=>{
   await click('doRaw');
   await p.waitForFunction(()=>document.getElementById('rawAnswer').textContent.includes('绝对值为 1'));
  };
  await direct();
  await click('pickFive');await result('genH',5);await result('genBound',28);
  await click('pickEnd');await result('genH',167);await result('genN','2,309');await result('genScore',-1);
  await click('pickMirror');await result('genN',65);await result('genH',15);await result('genBound','831,402');
  for(const example of certificate.mirror.raw_examples){
   await input('ordinal',example.ordinal);await click('generate');
   await probe(example.cuts,example.heavy);await direct();
  }
  for(const i of [0,831403,'-1','1.2','x','']){
   await input('ordinal',i);await click('generate');assert(await at('genResults').isHidden());
   assert((await text('genWarn')).length>0);
  }
  await click('lastKey');await result('genTag','第 831,402 组');
  await fill({ms:2,md:2});await click('generate');assert(await at('genResults').isHidden());
  await fill({ms:2,md:1});await at('md').press('Enter');await result('genScore',-1);
  const generated=await p.evaluate(()=>{
   let visits=0;
   const enumerate=(mode,s,h)=>{
    $('kind').value=mode;
    if(mode==='mirror'){$('ms').value=s;$('md').value=h}
    else {$('rs').value=s;$('rh').value=h}
    const a=plan(),seen=new Set();
    for(const i of new Set([0n,a.total/2n,a.total-1n])){
     const {t,y,score}=keyOf(a,i),key=[t,y].join('/');
     if(score!==-1n||seen.has(key))throw Error('invalid or repeated example');
     visits++;seen.add(key);
    }
    return Number(a.total);
   };
   for(let s=2;s<=25;s++)for(let d=0;d<s;d++)enumerate('mirror',s,d);
   const ranges=[];
   for(const s of [1,2,3,27]){
    const row={s,N:84*s+41,counts:{}};
    for(let h=5;h<=6*s+5;h++)row.counts[h]=enumerate('range',s,h);
    if(s<=3)ranges.push(row);
   }
   return {visits,ranges};
  });
  assert.deepEqual(generated.ranges,threshold.complete_mark_ranges);
  await click('pickFive');await fill({rs:1,rh:12});await click('generate');assert(await at('genResults').isHidden());
  await fill({rs:32,rh:101});await click('lastKey');await result('genScore','-1');
  const bound=BigInt(await at('ordinal').inputValue());
  assert(bound>2n**53n);await click('prevKey');assert.equal(await at('ordinal').inputValue(),String(bound-1n));
  const viewports=[1370,1100,920,780,460,390,320];
  for(const width of viewports){
   await p.setViewportSize({width,height:840});
   await click('openCalc');await fit();
   await click('openGen');await fit();
   await click('openData');await fit();
  }
  await p.setViewportSize({width:1370,height:1000});
  await result('countI','65');await result('countA','1');await result('countAll','66');
  await select('width',30);await result('countA','8,079');await result('totalWidth','该宽度共新增 44,640 组');
  assert.equal(await at('height').inputValue(),'14');
  await click('forwardN');await result('countA',0);await click('backN');await result('countA','8,079');
  const chart=p.locator('#hist button');
  assert.equal(await chart.count(),32);await click('scale');await result('scale','线性刻度');
  await chart.last().click();assert(await at('forwardN').isDisabled());await result('totalWidth','该宽度共新增 3,710 组');
  await select('height',5);await result('countA',2);
  await p.locator('#heights button').nth(13).click();await result('countA',532);
  await chart.first().click();assert(await at('backN').isDisabled());await result('countI',1);
  await click('scale');await result('scale','对数刻度');
  const tab=await p.evaluate(()=>{
   const rows=[];
   for(let n=1;n<=32;n++){
    chooseN(n);
    for(const tr of $('heights').querySelectorAll('tbody tr')){
     const [h,q,I,a,b,A]=[...tr.cells].map(e=>Number(e.textContent.replace(/,/g,'')));
     if(I!==Number(initial(n,h)))throw Error('initial count');
     rows.push([n,h,q,a,b,A]);
    }
   }
   return rows;
  });
  assert.deepEqual(tab,truth);assert.equal(tab.length,528);
  assert.deepEqual(requests,[]);assert.deepEqual(errors,[]);
  console.log(JSON.stringify({
   protocol,links:links.length,viewports,samples:samples.length,invalidInputs:bad.length,
   rawProfiles:scan.length,rawSets:scan.reduce((s,r)=>s+r[4],0),rawWitnesses:witnesses.length,
   constructed:generated.visits,directConstructions:4,largeOrdinal:String(bound),
   countRows:tab.length,firstArrivals:tab.reduce((s,r)=>s+r[5],0),requests,errors
  },null,2));
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
