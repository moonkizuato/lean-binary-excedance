// Open the actual offline page, exercise the controls and compare with Python.
'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {pathToFileURL,fileURLToPath}=require('node:url');
const {chromium}=require('playwright');
const root=path.resolve(__dirname,'..');
const read=name=>fs.readFileSync(path.join(root,'evidence','predict-'+name+'.csv'),'utf8')
 .trim().split(/\r?\n/).slice(1).map(s=>s.split(','));
const lens=read('lengths'),shifts=read('shifts'),cuts=read('cuts'),periods=read('periods');
const sizes=[320,344,360,364,365,366,375,390,412,440,480,494,495,496,520,600,
 680,739,740,741,768,820,919,920,921,976,1024,1112,1180,1280,1440,1680];
(async()=>{
 const browser=await chromium.launch({executablePath:process.env.BROWSER_BIN});
 try{
  const page=await browser.newPage({offline:true,locale:'zh-CN'});
  const errors=[],requests=[];
  page.on('pageerror',e=>errors.push(String(e)));
  page.on('request',r=>{if(!r.url().startsWith('file:'))requests.push(r.url())});
  page.on('console',m=>{if(m.type()==='error')errors.push(m.text())});
  await page.goto(pathToFileURL(path.join(root,'predict.html')).href);
  const protocol=await page.evaluate(()=>location.protocol);
  assert.equal(protocol,'file:');
  const links=await page.locator('a').evaluateAll(a=>a.map(e=>e.href));
  for(const url of links){
    assert(url.startsWith('file:'));
    const file=fileURLToPath(url);
    assert(!path.relative(root,file).startsWith('..')&&fs.statSync(file).isFile());
  }
  assert.equal(links.length,10);
  assert.equal(await page.innerText('#actual'),'5,810,954');
  assert.equal(await page.innerText('#guess'),'5,810,954');
  assert.equal(await page.innerText('#finite'),'43.0110%');
  assert.equal(await page.innerText('#success'),'43.0108%');
  assert.equal(await page.locator('.bit').count(),62);
  assert.equal(await page.locator('.bit.dn').count(),27);
  assert.equal(await page.locator('.bit.mark').count(),2);
  await page.click('[data-z="35/36"]');
  assert.match(await page.innerText('#delta'),/多猜中 48,142 次/);
  await page.click('[data-n="675580127"]');
  assert.match(await page.innerText('#clash'),/可以用 46 格/);
  await page.click('[data-n="675580128"]');
  assert.match(await page.innerText('#clash'),/无法达到/);
  for(const p of ['1','62'])await page.click('[data-p="'+p+'"]');
  assert.equal(await page.locator('.bit.mark').count(),0);
  assert.match(await page.innerText('#clash'),/可行/);
  await page.click('[data-x="-18"]');
  assert.equal(await page.inputValue('#cut'),'-18');
  await page.click('#reset');
  await page.fill('#length','675000001');
  await page.fill('#shift','0.5');
  assert.equal(await page.innerText('#guess'),'1');
  await page.selectOption('#tie','down');
  assert.equal(await page.innerText('#guess'),'0');
  assert.equal(await page.innerText('#finite'),'100.0000%');
  await page.fill('#cut','0');
  assert.equal(await page.innerText('#equal'),'1');
  assert.equal(await page.innerText('#less'),'0');
  await page.press('#move','Home');
  assert.equal(await page.inputValue('#shift'),'-3/2');
  await page.press('#move','End');
  assert.equal(await page.inputValue('#shift'),'7/2');
  await page.click('#reset');
  const tables=await page.evaluate(([lens,shifts,cuts])=>{
    const n=10n**12n;
    const raw=id=>$(id).textContent.replaceAll(',','');
    const l=lens.map(([s])=>{
      $('length').value=s;refresh();
      const a=Array.from($('hist').rows,r=>[...r.cells].map(e=>e.textContent.replaceAll(',','')));
      if(a.map(r=>r[0]).join(' ')!=='−2 −1 0 +1 +2')throw Error('signed bins');
      const ys=a.map(r=>r[1]),tot=ys.reduce((v,t)=>v+BigInt(t),0n);
      const pair=raw('cost').split(' ≤ 最小代价 ≤ ').map(t=>BigInt(t.replace('.','')));
      return [nNow,raw('actual'),raw('guess'),tot,...ys,...pair].map(String);
    });
    $('length').value=String(n);
    const h=shifts.map(([v])=>{
      $('shift').value=v;
      const hits=['up','down'].map(t=>{
        $('tie').value=t;refresh();
        if(!$('raw').textContent.includes('极限值为 '+str(hit(zNow))+'。'))throw Error('limit');
        const match=/猜中 (\d+) 个/.exec(raw('raw'));
        return match[1];
      });
      return [str(zNow),str(hit(zNow)),Number($('optimal').classList.contains('optimal')),...hits].map(String);
    });
    $('reset').click();
    const c=cuts.map(([v])=>{
      $('cut').value=v;refresh();
      return [str(xNow),str(law(xNow)),raw('less'),raw('equal')];
    });
    const p=Array.from({length:61},(_,i)=>{
      $('p').value=String(i+1);refresh();
      const row=conflict(pNow),marks=[...document.querySelectorAll('.bit.mark')];
      if(marks.length!==2||!marks.some(e=>e.classList.contains('dn'))||
         !$('clash').classList.contains('warm'))throw Error('witness');
      return row.map(String);
    });
    if(conflict(62n)!==null)throw Error('62');
    $('reset').click();
    return [l,h,c,p];
  },[lens,shifts,cuts]);
  assert.deepEqual(tables,[lens,shifts,cuts,periods]);
  const probes=await page.evaluate(()=>{
    let roots=0,floors=0,differences=0,histograms=0;
    for(let i=1n;i<=2048n;i++){
      const n=i*i*10n**(i%191n)+i,p=root(n);
      if(p*p>n||(p+1n)**2n<=n)throw Error('root');roots++;
      const a=i%401n-210n,b=i*i%1409n-771n,m=i%107n+1n,h=i%71n;
      let t=0n;
      for(let j=0n;j<h;j++)t+=BigInt(Math.floor(Number(a*j+b)/Number(m)));
      if(floorSum(h,m,a,b)!==t)throw Error('floor');floors++;
    }
    for(let i=1n;i<=512n;i++){
      const n=i<257n?START+i**3n:10n**(i%186n+13n)+19n*i;
      const x=frac(i%181n-75n,i%37n+1n),z=frac(i%77n-23n,19n);
      const v=compare(n,x);
      if(below(n,x)-below(n-1n,x)!==BigInt(v<0)||
         equal(n,x)-equal(n-1n,x)!==BigInt(v===0))throw Error('cut');
      differences++;
      for(const down of [false,true]){
        const before=new Map(hist(n-1n,z,down).map(([w,b])=>[w,b]));
        const after=new Map(hist(n,z,down).map(([w,b])=>[w,b]));
        const key=count(n)-guess(n,z,down);
        for(const w of new Set([key,...before.keys(),...after.keys()])){
          if((after.get(w)||0n)-(before.get(w)||0n)!==BigInt(w===key))throw Error('bin');
        }
        histograms++;
      }
    }
    for(const u of [15000n,15001n,15002n,15003n,15004n,15005n,10n**90n+3n]){
      const n=3n*u*u+1n,d=27n*(count(n)+155000n)-279n*u;
      if(A[Number(u%6n)]!==d)throw Error('rational');
      for(const sign of [-1n,0n,1n]){
        const q=10n**18n-1n,x=frac(d*q+sign,q),j=n===START?0n:below(n-1n,x);
        if(below(n,x)-j!==BigInt(sign>0n))throw Error('near equality');
        differences++;
      }
    }
    return {roots,floors,differences,histograms};
  });
  const invalid={
    length:['','0','675000000','-675000001','1e12','<b>12</b>','9'.repeat(201),'1'+'0'.repeat(201)],
    shift:['','1/0','-1.51','3.51','NaN','1/-2','1e-1','1.1.1','1/'.repeat(4),'0.'+'0'.repeat(19)],
    cut:['','-','1/0','1e3','9'.repeat(19),'1/'+'9'.repeat(19),'0.'+'1'.repeat(19),'1/2/3'],
    p:['','0','-1','63','3.5','5e1']
  };
  const rejected=await page.evaluate(spec=>{
    let k=0;
    for(const [id,list] of Object.entries(spec)){
      for(const v of list){
        $('reset').click();$(id).value=v;$(id).dispatchEvent(new Event('input'));
        if($(id).getAttribute('aria-invalid')!=='true')throw Error('invalid '+id+' '+v);
        if($('actual').textContent!=='5,810,954'||$('success').textContent!=='43.0108%'||
          $('equal').textContent!=='187,450'||pNow!==46n)throw Error('lost result');
        k++;
      }
    }
    $('reset').click();
    return k;
  },invalid);
  for(const width of sizes){
    await page.setViewportSize({width,height:980});
    const issues=await page.evaluate(()=>{
      for(const el of document.querySelectorAll('details'))el.open=true;
      const fail=[];
      for(const [n,z,x,p] of [[START,'1/2','0',1],[START+2n,'-1.5','18',2],[675580127n,'1','27',46],
          [675580128n,'1','-18',46],[10n**12n,'1','18',46],[10n**12n,'35/36','-27/2',62],
          [10n**30n,'7/2','80',61],[LIMIT,'111111111111111111/999999999999999998','18.000000000000000001',37]]){
        $('length').value=String(n);$('shift').value=z;$('cut').value=x;$('p').value=String(p);refresh();
        if(document.documentElement.scrollWidth>innerWidth)fail.push(['page',String(n).length]);
        for(const e of document.querySelectorAll('main,header,nav,section,article,footer,h1,h2,p,.controls,.stat,.panel,.tagrow,.distrow,.rulegrid,.toolbar,.ticks,button,figure,summary,.bit,table,td,th,label,dt,dd')){
          if(!e.getClientRects().length)continue;
          const b=e.getBoundingClientRect();
          if(b.left< -1||b.right>innerWidth+1||e.scrollWidth>e.clientWidth+1)
            fail.push([String(n).length,e.id||e.className,e.tagName,e.clientWidth,e.scrollWidth]);
        }
      }
      return fail;
    });
    assert.deepEqual(issues,[],'layout '+width+' '+JSON.stringify(issues.slice(0,6)));
  }
  assert.deepEqual(errors,[]);assert.deepEqual(requests,[]);
  console.log(JSON.stringify({protocol,offline:true,links:links.length,
    lengths:lens.length,shifts:shifts.length,cuts:cuts.length,periods:periods.length,
    ...probes,rejected,sizes,layoutsPerSize:8,errors,requests},null,2));
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
