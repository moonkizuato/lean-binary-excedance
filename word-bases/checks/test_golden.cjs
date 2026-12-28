// Browser test for the standalone file. The reader itself needs no dependencies.
"use strict";
const {chromium}=require('playwright');
const {pathToFileURL,fileURLToPath}=require('node:url');
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const root=path.resolve(__dirname,'..');
const load=f=>fs.readFileSync(path.join(root,'evidence',f),'utf8').trim().replace(/^\uFEFF/,'');
const csv=f=>load(f).split(/\r?\n/).slice(1).map(row=>row.split(',').map(Number));
const samples=JSON.parse(load('golden-witnesses.json')).examples;
const heights=load('golden-heights.csv').split(/\r?\n/).slice(1).map(line=>line.split(',')[3]);
const expected=csv('concentration-fibers.csv').slice(1),bits=csv('sparse-bits.csv');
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
  await p.goto(pathToFileURL(path.join(root,'golden.html')).href);
  const protocol=new URL(p.url()).protocol;
  assert.equal(protocol,'file:');
  const links=await p.locator('a').evaluateAll(es=>[...new Set(es.map(e=>e.href))]);
  for(const u of links){
   assert.equal(new URL(u).protocol,'file:');
   assert(fs.statSync(fileURLToPath(u)).isFile());
  }
  const at=id=>p.locator('#'+id),click=id=>at(id).click(),text=id=>at(id).textContent();
  const input=(id,value)=>at(id).fill(String(value)),select=(id,v)=>at(id).selectOption(String(v));
  const result=async(id,x)=>assert.equal(await text(id),String(x),id);
  const sample=i=>p.locator('#samples button').nth(i).click();
  const fit=async()=>assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),
   'horizontal overflow at '+p.viewportSize().width+' px');
  const viewports=[320,360,375,412,640,701,835,896,1040,1370];
  const pane=name=>p.locator('[data-pane="'+name+'"]').click();
  const fitEach=async()=>{
   for(const width of viewports){await p.setViewportSize({width,height:980});await fit()}
  };
  assert.equal(await at('height').inputValue(),'91');
  assert.equal(await at('rank').inputValue(),samples[4].ordinal);
  assert.equal(await p.locator('#hist button').count(),91);
  const table=await p.evaluate(()=>counts.slice(1).map(String));
  assert.equal(heights.length,305);assert.deepEqual(table,heights);
  const total=heights.reduce((s,x)=>s+BigInt(x),0n);
  assert.equal(total,1441926787200863235144634997410920071168n);
  assert.equal((await text('grand')).replaceAll(',',''),String(total));
  for(const s of samples){
   await select('height',s.H);await input('rank',s.ordinal);await click('go');
   const example=JSON.parse(await at('raw').inputValue());
   for(const key of ['t','H','N','ordinal','cuts','heavy','score'])assert.deepEqual(example[key],s[key],key);
   assert.deepEqual(example.light,Array.from({length:305},(_,i)=>i+1).filter(i=>!s.cuts.includes(i)));
   assert.equal(await p.locator('#diagram rect').count(),s.H);
  }
  await fitEach();
  await click('simple');await result('fullCount','1,411');
  assert(await at('prev').isDisabled());await click('next');assert.equal(await at('rank').inputValue(),'2');
  await click('prev');await click('mid');assert.equal(await at('rank').inputValue(),'706');
  await click('last');assert.equal(await at('rank').inputValue(),'1411');assert(await at('next').isDisabled());
  const bad=['0','-2','1412','','2.5','1e2','01','+1','1,411','<p>7</p>','9'.repeat(69)];
  const before=await at('raw').inputValue();
  for(const item of bad){
   await input('rank',item);await click('go');assert(await at('rankError').isVisible());
   assert.equal(await at('rank').getAttribute('aria-invalid'),'true');
   assert.equal(await at('raw').inputValue(),before);
  }
  await input('rank',' 4 ');await at('rank').press('Enter');
  assert(!(await at('rankError').isVisible()));assert.equal(await at('rank').inputValue(),'4');
  const chart=p.locator('#hist button');
  await chart.first().focus();await p.keyboard.press('ArrowRight');assert.equal(await at('height').inputValue(),'13');
  await p.keyboard.press('End');assert.equal(await at('height').inputValue(),'191');
  await p.keyboard.press('ArrowLeft');assert.equal(await at('height').inputValue(),'189');
  await p.keyboard.press('Home');assert.equal(await at('height').inputValue(),'11');
  await click('scale');await chart.last().click();assert.equal(await at('rank').inputValue(),'1');
  await click('scale');await click('peak');await click('last');assert.equal(await at('rank').inputValue(),samples[5].ordinal);
  await p.locator('#tableFold summary').click();await p.locator('#rawFold summary').click();
  await click('selectAll');assert(await at('raw').evaluate(e=>e.selectionStart===0&&e.selectionEnd===e.value.length));
  for(let k=1;k<=8;k++){
   await p.locator('#legend button').nth(k).click();assert(await p.locator('#cellTable tr.selected').count()>0);
  }
  assert.equal(await p.locator('#cellTable tr.selected td').last().textContent(),'-1');
  assert.equal(await p.locator('#cellTable tbody tr').count(),91);await fitEach();
  const scan=await p.evaluate(()=>{
   const keys=new Set();let other=0;
   for(let j=1n;j<=counts[11];j++){
    const ex=makeExample(11,j);
    keys.add(JSON.stringify(ex.cells.map(c=>[c.t,c.r])));
   }
   for(let h=13;h<=191;h+=2){
    for(const j of new Set([1n,atMiddle(h),counts[h]])){
     const ex=makeExample(h,j);
     if(ex.score!==-1n||ex.cells.at(-1).t!==305)throw Error('unranking');
     other++;
    }
   }
   return {keys:keys.size,other};
  });
  assert.equal(scan.keys,1411);assert.equal(scan.other,268);
  await pane('pairs');await result('maxCount',85);await result('vectorCount','21,696');await fitEach();
  await result('pairStatus','第 1 对，共 85 对');await click('nextPair');await result('pairStatus','第 2 对，共 85 对');
  await click('backPair');assert(await at('backPair').isDisabled());
  await select('v2','1');assert(await at('tilecanvas').isHidden());await result('pairStatus','0 对');
  await click('otherPair');assert(await at('tilecanvas').isVisible());assert.notEqual(await text('pairStatus'),'第 1 对，共 85 对');
  await click('maxPair');await click('minus');await result('maxCount',377);await result('pairStatus','第 1 对，共 377 对');
  await select('v0','-7');assert(await at('tilecanvas').isHidden());await select('length',1);assert(await at('otherPair').isDisabled());
  await click('plus');await select('length',7);await result('maxCount',85);
  const records=await p.evaluate(()=>{
   const rows=[];let verified=0;
   for(let n=1;n<=7;n++)for(const sign of [1,-1]){
     const c=enumerate(n,sign);
     const unique=new Set();
     for(const [key,entries] of c.bins){
       const target=c.decodeKey(key);
       if(target.reduce((x,y)=>x+y,0)!==n*(1+sign))throw Error('mass');
       for(const id of entries){
         const [a,b]=c.getPair(id);
         if(target.some((v,i)=>a.digits[i]+sign*b.digits[i]!==v))throw Error('vector mismatch');
         unique.add(id);verified++;
       }
     }
     if(unique.size!==c.num**2)throw Error('duplicate or missing');
     const sizes=Array.from(c.bins.values(),t=>t.length);
     const peak=sizes.reduce((x,y)=>Math.max(x,y),0);
     if(sign===1)rows.push([n,c.num,unique.size,c.bins.size,peak,sizes.filter(v=>v===peak).length]);
     else if(peak!==c.num)throw Error('difference maximum');
   }
   return {rows,verified};
  });
  assert.deepEqual(records.rows,expected);
  await pane('rates');await fitEach();
  const boundRows=[];
  for(let q=0;q<=7;q++){
   await select('light',q);
   const a=await p.evaluate(q=>{const c=cutoff(q);return [q,c.D,c.steps.length-1,c.bits,c.dyadic,c.bound]},q);
   assert.equal((await text('bits')).replaceAll(',',''),String(a[3]));assert.equal(await p.locator('#stepTable tr').count(),a[2]+1);
   boundRows.push(a);
  }
  assert.deepEqual(boundRows,bits);
  await p.locator('#rates details summary').click();await fitEach();
  const rates=await p.evaluate(()=>{
   const data=[];
   for(let i=-20;i<=20;i++){
    $('tilt').value=String(i);$('tilt').dispatchEvent(new Event('input'));
    const v=Array.from($('meters').querySelectorAll('b'),b=>Number(b.textContent));
    if(!(v[0]<v[1]&&v[1]<v[2]))throw Error('bounds');data.push(v);
   }
   return data;
  });
  for(let i=0;i<=40;i++){
    const z=2**((i-20)/10),b=(Math.sqrt(z+4)+Math.sqrt(z))**2/4,a=(Math.sqrt(z*z+4)+z)/2;
    for(const [j,y] of [a,(b+a*a/b)/2,b].entries())assert(Math.abs(y-rates[i][j])<=5.001e-7);
  }
  await click('resetTilt');assert.match(await text('parity'),/1\.690983/);
  await pane('mirror');assert.equal(await at('rank').inputValue(),samples[5].ordinal);
  assert.deepEqual(requests,[]);assert.deepEqual(errors,[]);
  console.log(JSON.stringify({
    protocol,links:links.length,viewports,samples:samples.length,invalidInputs:bad.length,
    heightRows:table.length,total:String(total),peak:samples[5].ordinal,smallKeys:scan.keys,otherRanks:scan.other,
    localPairs:records.verified,cutoffs:boundRows.length,weights:rates.length,requests,errors
  },null,2));
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
