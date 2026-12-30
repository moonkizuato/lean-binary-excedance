// Browser test for the standalone file. The reader itself needs no dependencies.
"use strict";
const {chromium}=require('playwright');
const {pathToFileURL,fileURLToPath}=require('node:url');
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const root=path.resolve(__dirname,'..');
const load=f=>fs.readFileSync(path.join(root,'evidence',f),'utf8').trim().replace(/^\uFEFF/,'');
const csv=f=>load(f).split(/\r?\n/).slice(1).map(row=>row.split(',').map(Number));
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
  await p.goto(pathToFileURL(path.join(root,'marked.html')).href);
  const protocol=new URL(p.url()).protocol;
  assert.equal(protocol,'file:');
  const links=await p.locator('a').evaluateAll(items=>items.map(a=>a.href));
  for(const href of links)assert(fs.statSync(fileURLToPath(href)).isFile());
  const at=id=>p.locator('#'+id),read=id=>at(id).textContent();
  assert.equal(await read('winner'),'(3, 0, 3)');
  assert.equal(await read('hist'),'2z² + 2z⁴');
  assert.equal(await read('topMass'),'2.0992');assert.equal(await read('allMass'),'1.900544');
  await at('next').click();assert.equal(await read('order'),'2 / 4 对');
  await at('prev').click();await at('prev').click();assert.equal(await read('order'),'4 / 4 对');
  await at('tie').click();
  assert.equal(await at('target').inputValue(),'1,3');
  assert.equal(await read('common'),'2 · 2 · 0');
  await p.locator('[data-z="1000"]').click();
  assert.equal(await at('target').inputValue(),'1,3');
  await at('best').click();
  assert.equal(await at('target').inputValue(),'2,2');
  assert.equal(await read('total'),'3 · 8 · 8 · 4 · 1');
  const moments=load('marked-moments.csv').split(/\r?\n/).slice(2,8).map(l=>l.split(','));
  const finite=await p.evaluate(()=>{
   const out=[];
   for(let n=1;n<=6;n++){
    const c=catalogue(n);
    const sum=c.rows.reduce((s,r)=>s+r.pairs.length,0);
    const a=weigh(c,800),factor=200n**BigInt(2*n);
    const rows=c.rows;
    for(const r of rows)for(const [f,g] of r.pairs){
     if(!f.v.every((x,i)=>x+g.v[i]===r.v[i]))throw Error('bad sum');
     for(const v of [f.v,g.v]){
      let end=0;
      v.forEach((x,i)=>{if(x){if(end>i||i>=end+x)throw Error('bad cut');end+=x}});
      if(end!==n)throw Error('terminal');
     }
    }
    function checkMoments(common){
     const values=c.rows.map(r=>counts(r,common?r.s:0,common?n:2*n));
     const max=values[0].map((_,j)=>Math.max(...values.map(q=>q[j])));
     const ties=max.map((h,j)=>values.filter(q=>q[j]===h).length);
     return [max.join(' '),ties.join(' ')];
    }
    out.push([n,c.size,sum,c.rows.length,a.best/factor,a.ref/factor,...checkMoments(true),...checkMoments(false)].map(String));
   }
   return out;
  });
  assert.deepEqual(finite,moments);
  const braces=csv('spacing-rates.csv').filter(([a,b])=>(a*1000)%b===0);
  const proof=await p.evaluate(ref=>{
   const found=new Set();let last=Infinity,changes=0,trials=0,ratios=0;
   const bands={growing:0,bounded:0,exact:0};
   for(let a=100;a<=2000;a++){
    const r=optimum(a);
    if(!r.ok||r.k>last||r.k>270)throw Error('spacing '+a);
    for(const [p,above] of [[r.lo,false],[r.lo+1n,true]]){
     const trial=trialTest(a,p);
     if(trial.k!==r.k||above!==(trial.sign===1)||decimalBase(fixed12(p))!==p)throw Error('trial '+a);
     trials++;
    }
    if(Number.isFinite(last)&&last!==r.k)changes++;
    last=r.k;found.add(r.k);
    const d=weigh(catalogue(3),a);
    const A=BigInt(a);
    const band=lossBand(a,r),name=a>=856?'exact':a>=698?'bounded':'growing';
    if(band.kind!==name)throw Error('regime '+a);
    bands[name]++;
    const D=1000000n;
    if(name==='bounded'){
     const B=band.limit;
     // Evaluate the monic quadratic at z² B and its predecessor.
     const check=m=>m*m*A*A-m*A*A*D-2n*1000n**2n*D*D;
     if(check(B)<0n||check(B-1n)>=0n)throw Error('rounding '+a);
    }
    if(name==='growing'&&band.limit!==null)throw Error('spurious upper bound');
    if(name==='exact'&&band.limit!==D)throw Error('incorrect exact bound');
    let prev=1n,cur=A*A;
    for(let n=1;n<=6;n++){
     const result=n===3?d:weigh(catalogue(n),a);
     if(result.ref!==cur||result.best<cur)throw Error('recurrence '+a+' '+n);
     if(band.limit!==null && result.best*D>band.limit*cur)throw Error('bound '+a+' '+n);
     const shown=BigInt(ratio6(result.best,cur).replace('.',''));
     const err=shown*cur-result.best*D;
     if(2n*err<=-cur||2n*err>cur)throw Error('display '+a+' '+n);
     [prev,cur]=[cur,A*A*(cur+2000000n*prev)];
     ratios++;
    }
    const sign=A**4n+2000000n*A**2n>2000000000000n;
    if(d.winners.length!==1||d.winners[0].tag!==(sign?'2,2,2':'3,0,3'))throw Error('finite '+a);
   }
   for(const [a,b,k,lo,hi] of ref){
    const u=optimum(a*1000/b);
    if(u.k!==k||u.lo!==BigInt(lo)||hi!==lo+1)throw Error('bracket '+a+'/'+b);
   }
   return {weights:1901,distinctSpacings:found.size,brackets:ref.length,changes,trials,ratios,bands};
  },braces);
  assert.equal(proof.distinctSpacings,162);
  assert.equal(proof.trials,3802);
  assert.equal(proof.ratios,11406);
  assert.deepEqual(proof.bands,{growing:598,bounded:158,exact:1145});
  await p.locator('[data-z="800"]').click();
  for(const n of [6,4,1,2,5,3]){
   await at('loss'+n).click();
   assert.equal(await at('n').inputValue(),String(n));
   assert.equal(await at('loss'+n).getAttribute('aria-pressed'),'true');
   assert.equal(await p.locator('.ratios [aria-pressed=true]').count(),1);
  }
  assert.equal(await read('exactLoss'),'长度 3 的精确比值为 1025 / 928。');
  assert.equal(await at('loss').getAttribute('data-band'),'bounded');
  await at('lossProof').locator('summary').click();
  const input=at('trial');
  await at('trialDemo').click();
  assert.equal(await read('verdict'),'上界不成立');
  assert.match(await read('trialSign'),/k = 9 · R\(9\) < 0/);
  assert.match(await read('trialText'),/最优间距是 8/);
  await at('trialLo').click();
  assert.equal(await input.inputValue(),'1.105121496558');
  assert.equal(await read('verdict'),'上界不成立');
  await at('trialHi').click();
  assert.equal(await input.inputValue(),'1.105121496559');
  assert.equal(await read('verdict'),'上界成立');
  await p.locator('[data-z="1000"]').click();
  await at('trialLo').click();
  assert.equal(await read('verdict'),'恰好达到最优增长率');
  assert.equal(await input.inputValue(),'2.000000000000');
  for(const s of ['','1','1.00099','-2','1e-2','10.001',' 1,2','NaN','1.2345678901234']){
   await input.fill(s);
   assert.equal(await input.getAttribute('aria-invalid'),'true',s);
   assert.equal(await read('trialSign'),'');
  }
  for(const s of ['1.001','1.001000000001','2.','10.000000000000']){
   await input.fill(s);
   assert.equal(await input.getAttribute('aria-invalid'),'false',s);
  }
  await at('trialHi').click();
  await at('why').locator('summary').click();
  assert.equal(await at('why').getAttribute('open'),'');
  await at('n').selectOption('6');assert.equal(await p.locator('#target option').count(),3975);
  const viewports=[320,360,390,414,640,768,820,1024,1370,1680];
  for(const width of viewports){
   await p.setViewportSize({width,height:930});
   for(const a of [100,500,697,698,800,855,856,1000,2000]){
    const result=await p.evaluate(a=>{
     $('z').value=a;$('z').dispatchEvent(new Event('input'));
     const clip=[...document.querySelectorAll('svg text')].some(t=>{
      const {x,y,width,height}=t.getBBox();
      const rect=t.ownerSVGElement.viewBox.baseVal;
      return x< -1||y< -1||x+width>rect.width+1||y+height>rect.height+1;
     });
     const cells=[...document.querySelectorAll('.ratios strong')];
     const fits=cells.every(c=>c.scrollWidth<=c.clientWidth+1&&c.clientWidth<=c.closest('button').clientWidth+1);
     return [document.documentElement.scrollWidth<=innerWidth,!clip&&fits,$('gist').innerText.includes('独占'),$('spacing').innerText.includes('k = 1，')];
    },a);
    assert.deepEqual(result,[true,true,a>=856,a>=698],width+' / '+a+' / '+result);
   }
  }
  await p.locator('[data-z="800"]').click();await at('n').selectOption('3');
  assert.equal(await at('target').inputValue(),'3,0,3');
  assert.deepEqual(requests,[]);assert.deepEqual(errors,[]);
  console.log(JSON.stringify({protocol,links:links.length,viewports,
   orderedPairs:finite.reduce((s,r)=>s+Number(r[2]),0),targets:finite.reduce((s,r)=>s+Number(r[3]),0),
   ...proof,requests,errors},null,2));
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
