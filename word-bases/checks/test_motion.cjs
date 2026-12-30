// Check the offline reader against a centered polynomial and two exact tables.
'use strict';
const {chromium}=require('playwright');
const {pathToFileURL,fileURLToPath}=require('node:url');
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const root=path.resolve(__dirname,'..');
const rows=file=>fs.readFileSync(path.join(root,'evidence',file+'.csv'),'utf8').trim()
    .replaceAll('\r','').split('\n').slice(1).map(s=>s.split(','));
function test(n,p,q) {
 const N=n-1n;
 // 4q^4 times the difference of the balanced split and the endpoint.
 return ((N-2n)*p*p+4n*p*q)**2n-(N%2n)*p**4n-4n*(2n*q*q+N*p*p)*q*q;
}
const widths=[320,360,390,414,570,690,720,721,768,900,950,951,980,1024,1280,1440,1680];
(async()=>{
 const browser=await chromium.launch({executablePath:process.env.BROWSER_BIN});
 try {
  const page=await browser.newPage({offline:true,locale:'zh-CN'});
  const errors=[],requests=[];
  page.on('pageerror',e=>errors.push(String(e)));
  page.on('request',r=>{if(!r.url().startsWith('file:'))requests.push(r.url())});
  page.on('console',m=>{if(m.type()==='error') errors.push(m.text())});
  await page.goto(pathToFileURL(path.join(root,'motion.html')).href);
  const protocol=await page.evaluate(()=>location.protocol);
  assert.equal(protocol,'file:');
  const links=await page.locator('a').evaluateAll(anchors=>anchors.map(a=>a.href));
  for(const u of links){
   const f=fileURLToPath(u);
   assert(f.startsWith(root+path.sep)&&fs.statSync(f).isFile(),f);
  }
  assert.equal(links.length,10);
  const ref=rows('shift-first'),coefficients=rows('shift-powers');
  const first=await page.evaluate(()=>[$('answer').dataset.phase,$('why').textContent]);
  assert.equal(first[0],'tie');assert(first[1].includes('1/1231'));
  assert.equal(test(8272323n,1n,1231n),0n);
  for(const [n,d,l,h,t,T,c,C] of ref){
   const s=await page.evaluate(n=>{
    $('n').value=n;$('apply').click();
    const {digits,z,Z}=state;
    return [String(digits),String(z),String(Z),$('proof').textContent,$('answer').dataset.phase];
   },n);
   assert.deepEqual(s.slice(0,3),[d,l,h]);assert.equal(s[4],'tie');
   for(const num of [t,T,c,C])assert(s[3].includes(num),[n,num,s[3]]);
   assert(test(BigInt(n),BigInt(l),10n**BigInt(d))<=0n);
   assert(test(BigInt(n),BigInt(h),10n**BigInt(d))>=0n);
  }
  let guarantees=0;
  for(const [r,g,b,...limits] of coefficients){
   const actual=await page.evaluate(r=>{
    $('rank').value=r;
    return places.map(d=>{
     $('digits').value=String(d);$('digits').dispatchEvent(new Event('change'));
     return [$('bound').querySelector('sup').textContent,$('cert').textContent,
             $('before').textContent,$('after').textContent];
    });
   },r);
   for(const [j,[L,cert,a,c]] of actual.entries()){
    assert.equal(L,limits[j]);assert(cert.includes('γ = '+g+'，B = '+b+'。'));
    assert.equal(a,(+r+1)+' 格非零');assert.equal(c,(+r+2)+' 格非零');guarantees++;
   }
  }
  assert.equal(guarantees,124);
  const samples=await page.evaluate(()=>{
   const data=[];
   for(let i=0n;i<320n;i++){
    const n=1429155n+i**4n*313n;
    const d=fixed(n);
    data.push([n,d.z,d.Z,d.Q]);
   }
   for(const n of [1429155n,1441793n,8272323n,10n**30n,10n**100n,10n**200n]){
    const d=fixed(n);data.push([n,d.z,d.Z,d.Q]);
   }
   return data.map(a=>a.map(String));
  });
  for(const v of samples){
   const [n,z,Z,Q]=v.map(BigInt);
   assert(Z-z<=1n&&test(n,z,Q)<=0n&&test(n,Z,Q)>=0n);
  }
  const cells=await page.evaluate(()=>{
   const out=[];
   for(const n of [1429155n,1429156n,1441793n,8272323n,10n**12n+1n,10n**40n]) {
    const d=fixed(n);
    for(const mode of ['wide','zoom']){
     const a=[];
     for(let k=0n;k<=40000n;k+=100n){
      const r=view(d,mode,'slider',k);
      a.push([String(r.l),String(r.u),r.side]);
     }
     out.push([String(n),mode,String(d.N*d.Q*count),a]);
    }
   }
   return out;
  });
  let probes=0;
  for(const [digit,mode,denom,tests] of cells){
   const n=BigInt(digit),v=BigInt(denom);
   assert.equal(tests[0][2],'two');
   assert.equal(tests.at(-1)[2],n<1441793n?'more':'three');
   for(const [l,h,side] of tests){
    const x=BigInt(l),y=BigInt(h);
    assert(x>0n&&x<=y);
    if(side==='two')assert(test(n,y,v)<0n);
    else { assert(test(n,x,v)>0n);assert.equal(side,512n*y<=v?'three':'more') }
    probes++;
   }
  }
  const bad=['','-1','1429154','0','1e12','1.5','12,999,123','9'.repeat(201)];
  for(const value of bad){
    await page.locator('#n').fill(value);await page.locator('#n').press('Enter');
    assert.equal(await page.locator('#n').getAttribute('aria-invalid'),'true');
  }
  await page.locator('[data-n="8272323"]').click();
  for(const [id,side] of [['correct','two'],['tie','tie'],['old','three'],['zoom','tie']]){
    await page.locator('#'+id).click();
    assert.equal(await page.locator('#answer').getAttribute('data-phase'),side);
  }
  await page.locator('#seek').press('Home');
  assert.equal(await page.locator('#answer').getAttribute('data-phase'),'two');
  await page.locator('#seek').press('End');
  assert.equal(await page.locator('#answer').getAttribute('data-phase'),'three');
  await page.evaluate(()=>{document.querySelectorAll('details').forEach(d=>d.open=true)});
  for(const width of widths){
    await page.setViewportSize({width,height:900});
    const issues=await page.evaluate(()=>{
      $('n').value='1'+'0'.repeat(200);$('apply').click();
      const problems=[...document.querySelectorAll('main,section,button,select,.result,details,pre,footer,.num,.strip')]
       .filter(e=>e.getBoundingClientRect().right>innerWidth+1||e.scrollWidth>e.clientWidth+1)
       .map(e=>[e.tagName,e.id,e.className,e.clientWidth,e.scrollWidth]);
      if(document.documentElement.scrollWidth>innerWidth)problems.push(['page']);
      if($('gain').offsetHeight>parseFloat(getComputedStyle($('gain')).lineHeight)*1.8)problems.push(['wrap']);
      return problems;
    });
    assert.deepEqual(issues,[],'layout at '+width+' '+JSON.stringify(issues));
  }
  assert.deepEqual(errors,[]);assert.deepEqual(requests,[]);
  console.log(JSON.stringify({protocol,offline:true,links:links.length,rows:ref.length,guarantees,
    brackets:samples.length,probes,rejected:bad.length,sizes:widths,requests,errors},null,2));
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
