// Cross-check the reader with a centered square and raw height polynomials.
'use strict';
const {chromium}=require('playwright');
const {pathToFileURL,fileURLToPath}=require('node:url');
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const root=path.resolve(__dirname,'..');
const cases=fs.readFileSync(path.join(root,'evidence','quartet-roots.csv'),'utf8').trim()
   .replaceAll('\r','').split('\n').slice(1).map(l=>l.split(','));
const widths=[320,360,375,390,414,460,461,570,690,710,711,768,900,920,921,1024,1180,1320,1440,1680];

function checkRow(row){
 const [n,p,q,a,t,u,v]=row.map(BigInt),N=n-1n;
 assert.ok(3n*a*p<=n*p-2n*q&&n*p-2n*q<3n*(a+1n)*p);
 const h=((N-2n)*p*p+4n*p*q)**2n-(N%2n)*p**4n;
 assert.equal(4n*t*p*p,h*q*q);
 function mass(k){
  const b=N-2n*k;
  return 4n*q**4n+(4n*b+2n*k-2n)*p*p*q*q+4n*b*(k-1n)*p**3n*q+b*(k-1n)**2n*p**4n;
 }
 assert.equal(u,mass(a));assert.equal(v,mass(a+1n));
}
(async()=>{
 const browser=await chromium.launch({executablePath:process.env.BROWSER_BIN});
 try{
  const page=await browser.newPage({offline:true,locale:'zh-CN'});
  const errors=[],requests=[];
  page.on('pageerror',e=>errors.push(String(e)));
  page.on('request',r=>{if(!r.url().startsWith('file:'))requests.push(r.url())});
  page.on('console',m=>{if(m.type()==='error')errors.push(m.text())});
  await page.goto(pathToFileURL(path.join(root,'quartet.html')).href);
  const protocol=await page.evaluate(()=>location.protocol);
  assert.equal(protocol,'file:');
  const links=await page.locator('a').evaluateAll(all=>all.map(a=>a.href));
  for(const u of links){
   const f=fileURLToPath(u);
   assert(f.startsWith(root+path.sep)&&fs.statSync(f).isFile(),f);
  }
  assert.equal(links.length,10);
  const sample=await page.evaluate(data=>{
   const out=[];
   for(const [s,power,lo,hi] of data){
    const n=BigInt(s),b=bracket(n);
    if(b.grid!==10n**BigInt(power)||b.a!==BigInt(lo)||b.b!==BigInt(hi))throw Error('grid '+s);
    const record=p=>{
     const {q,a,y,u,v}=evaluate(n,p,b.grid);
     out.push([n,p,q,a,y,u,v].map(String));
    };
    for(let i=0n;i<=128n;i++)record(b.l+(b.r-b.l)*i/128n);
    for(const k of [b.a-1n,b.a,b.b,b.b+1n,b.ref])record(k);
   }
   return out;
  },cases);
  sample.forEach(checkRow);
  const switches=await page.evaluate(()=>{
   let count=0;
   for(let n=675000001n;n<675000257n;n++){
    const b=bracket(n);
    for(const [label,phase] of [['before','three'],['after','four'],['nominal','four']]){
      probe(b,label);
      if($('answer').dataset.phase!==phase||$('invalid').textContent)throw Error('branch '+n);
      const m=model.current;
      for(const {positions,digits} of options(m)){
        if(positions[0]!==0n||positions.at(-1)!==n-1n||digits.reduce((a,b)=>a+b)!==2n*n)
          throw Error('sparse vector');
      }
      count++;
    }
   }
   return count;
  });
  for(const [id,phase,count,x] of [['round','four',1,'225011334'],['tie','four',2,'225011333'],
      ['start','four',1,'224993334'],['mirror','three',2,'337500000']]){
   await page.locator('[data-id='+id+']').click();
   assert.equal(await page.locator('#answer').getAttribute('data-phase'),phase);
   assert.equal(await page.locator('.ribbon').count(),count);
   assert((await page.locator('#sites').textContent()).includes(x));
  }
  const tie=await page.evaluate(()=>{
   const {m,tie:{l,r,q}}=tieExample();
   return [l,r,q,m.a,m.b].map(String);
  });
  const [l,r,q,a,b]=tie.map(BigInt);
  assert(l<=r&&r-l<=1n&&q===10n**45n&&a===225011333n);
  assert((2n*a-1n)*b>2n*a*a);
  function cross(z){
   const r=2n*q+(a-1n)*z;
   return z*z*((b-2n)*(r+z)**2n-b*r*r+2n*q*q);
  }
  assert(cross(l)<=0n&&cross(r)>=0n);
  await page.locator('#seek').press('Home');
  assert.equal(await page.locator('#answer').getAttribute('data-phase'),'three');
  await page.locator('#seek').press('End');
  assert.equal(await page.locator('#answer').getAttribute('data-phase'),'four');
  const bad=[['0','1','10000'],['675000000','1','10000'],['675054001','0','10000'],
    ['675054001','1','0'],['675054001','-2','20001'],['675054001','1','9999'],
    ['675054001','1','20000'],['675054001','1.5','15000'],['1'+'0'.repeat(121),'5','50002'],
    ['675054001','1','9'.repeat(501)],['1e9','3','40000'],['675000001','','10000']];
  await page.evaluate(bad=>{
   $('manual').open=true;
   for(const [n,p,q] of bad){
    const old=$('sites').textContent;
    $('n').value=n;$('p').value=p;$('q').value=q;$('apply').click();
    if(!$('invalid').textContent||$('sites').textContent!==old)throw Error('invalid input');
   }
   $('n').value='675054001';$('p').value='10';$('q').value='100004';$('apply').click();
   if($('invalid').textContent||$('p').value!=='5'||$('q').value!=='50002')throw Error('fraction');
   document.querySelectorAll('details').forEach(d=>d.open=true);
  },bad);
  for(const width of widths){
   await page.setViewportSize({width,height:900});
   const issues=await page.evaluate(()=>{
    const list=[];
    for(const id of ['tie','mirror','max']){
     if(id==='max'){$('n').value='1'+'0'.repeat(120);$('useN').click()}
     else preset(id);
     if($('invalid').textContent)list.push([id,'inputs']);
     for(const e of document.querySelectorAll('main,section,button,details,pre,footer,.ribbon,.large,.digits,.readout,dd,.positions span')){
       if(e.getBoundingClientRect().right>innerWidth+1||e.scrollWidth>e.clientWidth+1)
         list.push([id,e.tagName,e.id,e.className,e.clientWidth,e.scrollWidth]);
     }
     // Diamonds straddle adjacent spans. Check the text and the actual ribbon separately.
     for(const e of document.querySelectorAll('.line span')){
       const range=document.createRange();range.selectNodeContents(e);
       if(range.getBoundingClientRect().width>e.clientWidth+1)list.push([id,'gap text']);
       if(e.getBoundingClientRect().right+9>innerWidth)list.push([id,'diamond']);
     }
     if(document.documentElement.scrollWidth>innerWidth)list.push([id,'page']);
    }
    return list;
   });
   assert.deepEqual(issues,[],'layout at '+width+' '+JSON.stringify(issues));
  }
  assert.deepEqual(errors,[]);assert.deepEqual(requests,[]);
  console.log(JSON.stringify({protocol,offline:true,links:links.length,brackets:cases.length,
    probes:sample.length,switches,tie,rejected:bad.length,sizes:widths,requests,errors},null,2));
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
