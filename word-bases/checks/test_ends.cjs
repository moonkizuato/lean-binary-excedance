// Exercise the reader as an offline file. All reference comparisons use
// the two unsimplified masses, independent of the page's shifted product.
'use strict';
const {chromium}=require('playwright');
const {pathToFileURL,fileURLToPath}=require('node:url');
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const root=path.resolve(__dirname,'..');
const rows=fs.readFileSync(path.join(root,'evidence/sparse-ends.csv'),'utf8').trim().split(/\r?\n/).slice(1);
(async()=>{
 const browser=await chromium.launch({
  ...(process.env.BROWSER_BIN?{executablePath:process.env.BROWSER_BIN}:{}),
  headless:true,args:['--disable-background-networking','--disable-component-update','--no-first-run']
 });
 const errors=[],requests=[];
 try{
  const p=await browser.newPage({locale:'zh-CN',offline:true,viewport:{width:1360,height:980}});
  p.setDefaultTimeout(15000);
  p.on('pageerror',e=>errors.push(e.message));
  p.on('console',m=>{if(m.type()==='error')errors.push(m.text())});
  p.on('request',r=>{if(!r.url().startsWith('file:'))requests.push(r.url())});
  await p.goto(pathToFileURL(path.join(root,'ends.html')).href);
  const protocol=new URL(p.url()).protocol;
  assert.equal(protocol,'file:');
  const links=await p.locator('a').evaluateAll(nodes=>nodes.map(a=>a.href));
  for(const href of links){
   const f=fileURLToPath(href);
   assert(f.startsWith(root+path.sep)&&fs.statSync(f).isFile(),href);
  }
  const by=id=>p.locator('#'+id),read=id=>by(id).textContent(),click=id=>by(id).click();
  const enter=async(id,v)=>{await by(id).fill(v);await by(id).press('Enter')};
  const winners=()=>p.locator('#rows .win').count();
  assert.equal(await read('last'),'5,457,795');
  assert.equal(await read('signed'),'G = -1,037,184');
  assert.equal(await winners(),1);
  await click('next');
  assert.equal(await read('signed'),'G = +693,712');
  assert.deepEqual(await p.locator('.win .tick b').allTextContents(),
   ['2,728,897','5,457,797','2,728,898','2,728,898','5,457,797','2,728,897']);
  assert.equal(await winners(),2);
  assert.equal(await read('hi'),'zₙ < 0.000999999963304725');
  assert.equal(await read('lo'),'zₙ > 0.000999999963304724');
  await click('prev');await click('prev');
  assert.equal(await read('signed'),'G = -2,768,080');
  await click('jumpL');assert.equal(await by('length').inputValue(),'5457795');
  await enter('length','5500001');assert.equal(await winners(),1);
  await enter('length','5500002');assert.equal(await winners(),0);
  assert.match(await read('verdict'),/完整名单未定/);
  assert.equal(await p.locator('.mid').count(),2);
  assert(await p.locator('.mid .status').first().textContent().then(t=>t.includes('排名未定')));
  await by('proof').locator('summary').click();assert.match(await read('window'),/ > /);
  await enter('length','3');assert(await by('prev').isDisabled());
  await click('useN');assert(await by('bracket').isHidden());
  await click('minFixed');assert.equal(await read('lo'),'zₙ > 0.001953124608116363');
  await click('fixedNext');assert.equal(await read('hi'),'zₙ < 0.001953123925572403');
  await p.locator('[data-weight="1/512"]').click();
  assert.equal(await read('last'),'1,429,154');
  await p.locator('#neighbors button').last().click();
  assert.equal(await winners(),1);assert.equal(await read('signed'),'G = +260,352');
  await enter('weight',' 02 / 02462 ');
  assert.equal(await by('weight').inputValue(),'1/1231');
  assert.equal(await read('last'),'8,272,323');assert.equal(await read('signed'),'G = 0');
  await click('later');await click('usePair');
  assert.equal(await read('last'),'1,604,571,587');assert.equal(await read('signed'),'G = 0');
  await click('earlier');await click('usePair');
  assert.equal(await winners(),2);assert(await by('earlier').isDisabled());
  for(const [id,invalid,ok] of [
    ['weight',['','0','1/0','0/1000','1/511','-1/-1024','1/1.2','1/1e6','1/2/3','1/'+'1'.repeat(121)],'3/4096'],
    ['length',['','2','-5','3.1','4,000','2e8'],'10177212'],
    ['fixed',['','0','1429154','5.2','-1429155','1e8'],'5457796']]){
   for(const s of invalid){
    await enter(id,s);
    assert.equal(await by(id).getAttribute('aria-invalid'),'true',id+' '+s);
   }
   await enter(id,ok);assert.equal(await by(id).getAttribute('aria-invalid'),'false');
  }
  const proof=await p.evaluate(rows=>{
   function check(cond,msg){if(!cond)throw Error(msg)}
   const direct=(a,b,n)=>{
    const x=(n-1n)/2n,y=n-1n-x;
    const left=(2n*b+(x-1n)*a)*(2n*b+(y-1n)*a)*a*a;
    return left-b*b*(2n*b*b+(n-1n)*a*a);
   };
   let cutoffs=0,brackets=0,oddTies=0;
   function compare(a,b){
    let l=3n,h=6n*b*b/(a*a)+3n;
    check(direct(a,b,l)<0n&&direct(a,b,h)>0n,'reference endpoints');
    while(h-l>1n){
     const m=(h+l)/2n;
     if(direct(a,b,m)>0n)h=m;else l=m;
    }
    check(l===last(a,b),'cutoff '+a+'/'+b);
    check(info(a,b,l-1n).count===1&&info(a,b,l).e&&!info(a,b,h).e,'neighbors');
    check(info(a,b,h).count===(h%2n?1:2),'central coverage');
    for(const n of [3n,l-1n,l,h,2n*h])check(gap(a,b,n)===direct(a,b,n),'sign polynomial');
    cutoffs++;
    return l;
   }
   for(const row of rows){
    const [s,...r]=row.split(','),[a,b]=s.split('/').map(BigInt),n=compare(a,b);
    const signs=[n-1n,n,n+1n].map(v=>direct(a,b,v));
    check([n,...signs,n/2n,(n+1n)/2n,Number(signs[1]===0n)].join(',')===r.join(','),'CSV '+s);
    select(s);check(L===n&&N===n&&$('last').textContent.replaceAll(',','')===String(n),'render '+s);
   }
   for(let d=512n;d<=1536n;d++)compare(1n,d);
   for(let i=1n;i<=116n;i++){
    const a=10n**i-1n,b=(514n+i)*a+13n;
    compare(a,b);compare(1n,10n**i+512n);
   }
   let prior=511n;
   for(let k=1;k<=100;k++){
    const {m,u,n}=pair(k);
    check(m>prior&&(3n*m-2n)**2n-3n*u*u===-2n,'descent '+k);
    prior=m;
    check(n===compare(1n,m)&&direct(1n,m,n)===0n&&info(1n,m,n).count===2,'tie '+k);
    oddTies++;
   }
   let prev=null;
   for(let i=0n;i<144n;i++){
    const n=i<128n?1429155n+i:10n**(16n*(i-128n)+15n)+7n;
    const {lo,hi,b,d,exact}=bracket(n);
    check(lo>0n&&hi===lo+1n&&b===10n**BigInt(d)&&hi*512n<=b,'grid '+n);
    check(direct(lo,b,n)<=0n&&direct(hi,b,n)>0n&&exact===(direct(lo,b,n)===0n),'crossing '+n);
    if(prev)check(prev.lo*b>prev.b*hi,'strict decrease');
    prev={lo,b};
    brackets++;
   }
   return {cutoffs,brackets,oddTies,csvRows:rows.length};
  },rows);
  assert.equal(proof.csvRows,20);
  assert.equal(proof.cutoffs,1377);
  assert.equal(proof.brackets,144);
  const sizes=[320,360,390,414,490,640,768,790,791,820,1024,1360,1680];
  for(const width of sizes){
   await p.setViewportSize({width,height:940});
   const result=await p.evaluate(()=>{
    const out=[];
    for(const k of [0,1,2,3,4,5]){
     if(k===0){select('1/1000');setPair(1);solve(5457796n)}
     if(k===1)show(L+1n);
     if(k===2){select('1/1231');show(L)}
     if(k===3){show(10n**255n);solve(N)}
     if(k===4){setPair(100);$('usePair').click()}
     if(k===5){select('1/512');show(3n)}
     document.querySelectorAll('details').forEach(t=>t.open=k>=3);
     const wide=[...document.querySelectorAll('.wrap,.panel,.track,.tick,.neighbors,.neighbors button,.control,.result,.choice,.gapbox,.interval,.rowhead')].filter(e=>e.scrollWidth>e.clientWidth+1);
     if(document.documentElement.scrollWidth>innerWidth||wide.length)out.push([k,innerWidth,document.documentElement.scrollWidth,wide.map(e=>[e.className,e.scrollWidth,e.clientWidth])]);
    }
    return out;
   });
   assert.deepEqual(result,[],JSON.stringify(result).slice(0,500));
  }
  assert.deepEqual(requests,[]);assert.deepEqual(errors,[]);
  console.log(JSON.stringify({protocol,offline:true,links:links.length,...proof,sizes,requests,errors},null,2));
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
