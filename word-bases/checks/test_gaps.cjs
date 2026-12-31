// Browser validation with quadratic bisection and direct mass comparisons.
'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {pathToFileURL,fileURLToPath}=require('node:url');
const {chromium}=require('playwright');
const root=path.resolve(__dirname,'..');
const table=fs.readFileSync(path.join(root,'evidence','gap-switches.csv'),'utf8')
  .trim().split(/\r?\n/).slice(1).map(s=>s.split(','));
const sizes=[320,360,375,390,395,396,412,480,570,571,640,720,768,790,791,860,970,971,1024,1180,1320,1440,1680];
function endpoint(n,b,c){
  let l=0n,r=n;
  while(r-l>1n){
    const d=(l+r)/2n;
    if(27n*d*d+c<b*d+16n*n)l=d;else r=d;
  }
  const a=(n-l+2n)/3n;
  assert(n-3n*a<=l && n-3n*(a-1n)>l);
  return a;
}
function verifyTick(vals){
  const [n,a,l,r,g]=vals.map(BigInt),N=n-1n;
  assert.equal(l+1n,r);
  for(const p of [l,r]){
    function score(k){
      const t=k-1n;
      // Expand Q_k into the coefficients of total tile counts.
      return 4n*g**4n+(4n*(N-2n*k)+2n*t)*g*g*p*p
        +4n*(N-2n*k)*t*g*p**3n+(N-2n*k)*t*t*p**4n;
    }
    const u=score(a),v=score(a+1n);
    assert(p===l ? u>v : u<v);
    const i=N/2n,j=N-i;
    const y=g*g*(2n*g+(i-1n)*p)*(2n*g+(j-1n)*p);
    assert((p===l?u:v)>y);
    assert(3n*a*p<=n*p-2n*g && n*p-2n*g<3n*(a+1n)*p);
  }
}
function solve(n){
  const a=endpoint(n,89n,31n),b=endpoint(n,57n,17n);
  assert(b-a===0n||b-a===1n);
  return [a,b];
}
(async()=>{
 const browser=await chromium.launch({executablePath:process.env.BROWSER_BIN});
 try{
  const page=await browser.newPage({offline:true,locale:'zh-CN'});
  const errors=[],requests=[];
  page.on('pageerror',e=>errors.push(String(e)));
  page.on('request',r=>{if(!r.url().startsWith('file:'))requests.push(r.url())});
  page.on('console',m=>{if(m.type()==='error')errors.push(m.text())});
  await page.goto(pathToFileURL(path.join(root,'gaps.html')).href);
  const protocol=await page.evaluate(()=>location.protocol);
  assert.equal(protocol,'file:');
  const links=await page.locator('a').evaluateAll(all=>all.map(a=>a.href));
  for(const u of links){
    const f=fileURLToPath(u);
    assert(f.startsWith(root+path.sep)&&fs.statSync(f).isFile(),f);
  }
  assert.equal(links.length,10);
  assert.equal(await page.locator('#total').textContent(),'20');
  assert.deepEqual(await page.locator('.card').evaluateAll(c=>c.map(e=>e.dataset.k)),
    ['333333076733','333333076734']);
  await page.locator('#next').click();
  assert.equal(await page.locator('#ordinal').inputValue(),'2');
  await page.locator('#prev').click();
  await page.locator('#last').click();
  assert.equal(await page.locator('#ordinal').inputValue(),'20');
  assert(await page.locator('#next').isDisabled());
  await page.locator('#first').click();
  assert(await page.locator('#prev').isDisabled());
  await page.locator('#range').press('End');
  assert.equal(await page.locator('#ordinal').inputValue(),'20');
  await page.locator('#range').press('Home');
  assert.equal(await page.locator('#ordinal').inputValue(),'1');
  await page.locator('#diagram rect.point').nth(3).click();
  assert.equal(await page.locator('#ordinal').inputValue(),'4');
  await page.locator('#ordinal').fill('12');
  await page.locator('#go').click();
  assert.equal(await page.locator('#ordinal').inputValue(),'12');
  await page.locator('[data-n="675054001"]').click();
  const tick=await page.evaluate(()=>{
    const {a,lo,hi}=exact(state.now,state.now.a);
    return [String(a),lo,hi];
  });
  assert.deepEqual(tick,['225011333','0.0000999952781003324042211893','0.0000999952781003324042211894']);
  await page.locator('[data-n="675000001"]').click();
  assert.equal(await page.locator('.card').count(),1);
  assert(await page.locator('#radical').isHidden());
  await page.locator('[data-n="10^30"]').click();
  await page.locator('#last').click();
  assert.equal(await page.locator('#ordinal').inputValue(),'19005304595');
  const invalid=['','-1','0','5.2','1e9','3,00','675000000','10^201','10^09',
      '1'+'0'.repeat(199)+'1','9'.repeat(202),'0x1234'];
  const badSteps=['','0','-1','21','2.4','1e4'];
  await page.evaluate(([invalid,bad])=>{
   for(const raw of invalid){
     $('length').value=raw;submit();
     if(!$('err').textContent||!$('results').hidden||state.now)throw Error('length accepted');
   }
   $('length').value='1,000,000,000,001';submit();
   if(state.now.total!==20n||$('results').hidden||$('err').textContent)throw Error('recovery');
   for(const raw of bad){
     $('ordinal').value=raw;$('go').click();
     if(!$('errStep').textContent||state.i!==1n)throw Error('step accepted');
   }
   $('ordinal').value='19';$('go').click();
   if($('errStep').textContent||state.i!==19n)throw Error('step recovery');
  },[invalid,badSteps]);
  const readings=await page.evaluate(rows=>rows.map(([n])=>{
    const m=calculate(BigInt(n));
    const values=[m.n,m.a,m.b,m.c,m.early,m.c-m.b,m.total+1n].map(String);
    const ticks=[];
    for(let i=1n;i<=m.total&&i<=40n;i++){
      const z=exact(m,m.a+i-1n);
      ticks.push([m.n,z.a,z.l,z.r,z.G].map(String));
    }
    if(m.total>40n){
      for(const i of [m.total/2n,m.total]){
        const z=exact(m,m.a+i-1n);
        ticks.push([m.n,z.a,z.l,z.r,z.G].map(String));
      }
    }
    return {values,ticks};
  }),table);
  assert.deepEqual(readings.map(x=>x.values),table);
  const ticks=readings.flatMap(x=>x.ticks);
  ticks.forEach(verifyTick);
  const probes=await page.evaluate(()=>{
    const data=[];
    for(let k=0n;k<2048n;k++){
      // Alternate short lengths and numbers close to a quadratic boundary.
      const d=20002n+k*177n;
      for(const n of [675000001n+137n*k,(27n*d*d-89n*d+31n)/16n+k%7n-3n]){
        const m=calculate(n);
        data.push([n,m.a,m.b].map(String));
      }
    }
    return data;
  });
  for(const row of probes){
    const [n,a,b]=row.map(BigInt);
    assert.deepEqual(solve(n),[a,b]);
  }
  for(const width of sizes){
    await page.setViewportSize({width,height:940});
    const issues=await page.evaluate(()=>{
      const failures=[];
      for(const n of [675000001n,675054001n,1000000000001n,10n**30n,10n**200n]){
        document.querySelectorAll('details').forEach(el=>el.open=true);
        $('length').value=String(n);submit();
        if(!state.now||$('err').textContent){failures.push(['input',String(n)]);continue}
        if(state.now.total)choose(state.now.total);
        for(const el of document.querySelectorAll('main,header,nav,footer,button,section,details,article,dl,dd,form,.top,.counter,.controls,.card,.grid,.digits,.proof,h1,h2,h3')){
          if(el.getBoundingClientRect().right>innerWidth+1||el.scrollWidth>el.clientWidth+1)
            failures.push([n.toString().length,el.tagName,el.id,el.className,el.clientWidth,el.scrollWidth]);
        }
        const boxes=[...$('diagram').querySelectorAll('text')].map(el=>el.getBoundingClientRect());
        if(boxes.some((b,j)=>j&&b.left<boxes[j-1].right))failures.push(['ticks',width,n.toString().length]);
        if(document.documentElement.scrollWidth>innerWidth)failures.push(['page',width]);
      }
      return failures;
    });
    assert.deepEqual(issues,[],'layout at '+width+' '+JSON.stringify(issues.slice(0,7)));
  }
  assert.deepEqual(errors,[]);assert.deepEqual(requests,[]);
  console.log(JSON.stringify({protocol,offline:true,links:links.length,rows:table.length,
    tick,brackets:ticks.length,probes:probes.length,rejected:invalid.length+badSteps.length,
    sizes,layoutsPerSize:5,errors,requests},null,2));
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
