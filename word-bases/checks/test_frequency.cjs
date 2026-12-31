// Offline UI checks. Count the raw progressions without the correction table.
'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {pathToFileURL,fileURLToPath}=require('node:url');
const {chromium}=require('playwright');
const root=path.resolve(__dirname,'..');
const read=name=>fs.readFileSync(path.join(root,'evidence',name+'.csv'),'utf8')
  .trim().split(/\r?\n/).slice(1).map(s=>s.split(','));
const table=read('early-frequency'),cuts=read('early-distribution');
const sizes=[320,344,360,375,390,412,440,490,491,510,570,630,631,680,768,819,880,881,907,990,1024,1180,1280,1440,1680];
const START=675000001n;
function block(d){
  const a=(27n*d*d-89n*d+31n)/16n+1n;
  const b=(27n*d*d-57n*d+17n)/16n;
  const first=a+(3n+d%3n-a%3n)%3n,last=b-(3n+b%3n-d%3n)%3n;
  return {first,last,size:(last-first)/3n+1n};
}
function threshold(n,b,c){
  let l=0n,r=n;
  while(r-l>1n){
    const d=(l+r)/2n;
    if(27n*d*d+c<b*d+16n*n)l=d;else r=d;
  }
  return l;
}
const initial=Array.from({length:48},(_,j)=>block(20002n+BigInt(j)).size);
function raw(n){
  const d=threshold(n,89n,31n);
  if(d<20002n)return 0n;
  let total=0n;
  for(let j=0;j<48;j++){
    const f=20002n+BigInt(j);
    if(f>=d)break;
    const m=1n+(d-1n-f)/48n;
    total+=m*initial[j]+16n*m*(m-1n);
  }
  const {first,last}=block(d);
  return total+(n<first?0n:1n+((n<last?n:last)-first)/3n);
}
function verify(row){
  const [n,d,c,a,b,early,y,scaled]=row.map(BigInt);
  const actual=threshold(n,89n,31n),nominal=threshold(n,57n,17n);
  assert.equal(d,nominal+1n);
  assert.equal(c,raw(n));
  assert.equal(a,(n+2n-actual)/3n);
  assert.equal(b,(n+2n-nominal)/3n);
  assert.equal(early,b-a);
  assert.equal(y,81n*c-16n*n+10801080027n);
  const t=27n*y*y*10n**12n;
  assert(16n*n*scaled**2n<=t && t<16n*n*(scaled+1n)**2n);
}
(async()=>{
 const browser=await chromium.launch({executablePath:process.env.BROWSER_BIN});
 try{
  const page=await browser.newPage({offline:true,locale:'zh-CN'});
  const errors=[],requests=[];
  page.on('pageerror',e=>errors.push(String(e)));
  page.on('request',r=>{if(!r.url().startsWith('file:'))requests.push(r.url())});
  page.on('console',m=>{if(m.type()==='error')errors.push(m.text())});
  await page.goto(pathToFileURL(path.join(root,'frequency.html')).href);
  const protocol=await page.evaluate(()=>location.protocol);
  assert.equal(protocol,'file:');
  const links=await page.locator('a').evaluateAll(a=>a.map(e=>e.href));
  for(const url of links){
    const f=fileURLToPath(url);
    assert(f.startsWith(root+path.sep)&&fs.statSync(f).isFile(),f);
  }
  assert.equal(links.length,11);
  const value=async id=>(await page.locator('#'+id).textContent()).replaceAll(',','');
  const click=id=>page.locator('#'+id).click();
  const enter=async val=>{
    await page.locator('#input').fill(val);
    await page.locator('#input').press('Enter');
  };
  assert.equal(await value('n'),'675054001');
  assert.equal(await value('count'),'10085');
  await click('start');
  assert.equal(await value('n'),'675023749');
  assert.equal(await value('count'),'1');
  assert(await page.locator('#prev').isDisabled());
  await click('next');
  assert.equal(await value('n'),'675023752');
  await click('high');
  assert.equal(await value('count'),'13334');
  await click('next');
  assert.equal(await value('n'),'675091253');
  await click('prev');
  assert.equal(await value('n'),'675063748');
  await click('far');
  assert.equal(await value('n'),'5063170598826');
  assert.equal(await page.locator('#input').inputValue(),'1000000000000');
  await click('trillion');
  assert.equal(await value('count'),'197397852657');
  await page.locator('#scrub').press('ArrowLeft');
  assert.equal(await value('count'),'197397852656');
  await page.locator('#scrub').press('ArrowRight');
  assert.equal(await value('n'),'1000000000001');
  await click('low');
  assert.equal(await value('n'),'999999981637');
  await page.locator('#strip button').nth(7).click();
  assert.equal(await value('n'),'999999981638');
  await click('huge');
  assert.equal(await value('n'),String(10n**30n));
  await click('byN');
  await enter('675,054,001');
  assert.equal(await value('count'),'10085');
  const invalid=['','-1','1.0','10e9','10^02','10^-1','10^201','1,00,000,000','1 000 000 000',
    '675000000','+675000001','0675000001','<svg onload=alert(1)>','11^20','1'.repeat(201)];
  const badRanks=['0','-2','2.8','1,2','10^199','10^200','00','9'.repeat(199)];
  for(const [id,vals] of [['byN',invalid],['byR',badRanks]]){
    await click(id);
    for(const input of vals){
      await enter(input);
      assert(await value('message'),input);
      assert.equal(await value('n'),'675054001');
      assert.equal(await page.locator('#input').getAttribute('aria-invalid'),'true');
    }
  }
  await enter('10^198');
  assert.equal(await value('count'),String(10n**198n));
  assert.equal(await value('message'),'');
  await click('byN');
  await enter('10^200');
  assert.equal(await value('n'),String(10n**200n));
  assert(await page.locator('#next').isDisabled());
  await enter(String(START));
  assert.equal(await value('count'),'0');
  assert.equal(await value('percent'),'0.000000%');
  assert(await page.locator('#prev').isDisabled());
  await page.locator('#scrub').press('Home');
  assert.equal(await value('n'),String(START));
  await page.locator('#scrub').press('End');
  assert.equal(await value('n'),'675063750');
  await page.locator('#plot').click();
  assert(Math.abs(Number(await value('n'))-675031876)<130);
  const readings=await page.evaluate(t=>t.map(([s])=>{
    const n=BigInt(s);
    const m=calculate(n);
    return [n,m.d,m.c,Number(m.early),m.y,normFloor(n,m.y,12),m.c?select(m.c):0n,select(m.c+1n)].map(String);
  }),table);
  assert.deepEqual(readings,table);
  const chart=await page.evaluate(()=>{
    const rows=[];
    for(let i=0;i<=16;i++){
      $('cut').value=String(i);$('cut').dispatchEvent(new Event('input'));
      const values=[...$('bars').querySelectorAll('.barline')].map(e=>e.children[1].textContent.replaceAll(',','').split(' / '));
      rows.push([$('cutLabel').textContent,values.map(v=>v[0]),values.map(v=>v[1])]);
    }
    return rows;
  });
  assert.equal(chart.length,cuts.length);
  cuts.forEach((row,j)=>{
    assert.deepEqual(chart[j],['Y ≤ '+(35+22*j/16),row.slice(5),row.slice(2,5)]);
    assert.equal(Number(row[5]),Number(row[6])+Number(row[7]));
    assert.equal(Number(row[2]),Number(row[3])+Number(row[4]));
  });
  const ns=[];
  for(let j=0n;j<1024n;j++){
    const d=20002n+177n*j;
    const {first,last}=block(d);
    ns.push(START+97n*j,first+j%7n-3n,last+j%9n-4n,10n**(9n+j%191n)+431n*j);
  }
  const data=await page.evaluate(xs=>xs.map(s=>{
    const m=calculate(BigInt(s));
    return [m.n,m.d,m.c,m.actual,m.nominal,Number(m.early),m.y,m.norm.replace('.','')].map(String);
  }),ns.map(String));
  data.forEach(verify);
  const ranks=await page.evaluate(()=>{
    const out=[];
    for(let i=0n;i<512n;i++){
      for(const r of [1n+i*113n,10n**(5n+i%193n)+17n*i]){
        out.push([String(r),String(select(r))]);
      }
    }
    return out;
  });
  for(const [a,b] of ranks){
    const r=BigInt(a),n=BigInt(b);
    assert.equal(raw(n-1n),r-1n);assert.equal(raw(n),r);
  }
  for(const width of sizes){
    await page.setViewportSize({width,height:900});
    const issues=await page.evaluate(()=>{
      $('values').open=true;
      $('method').open=true;
      const fail=[];
      const cases=[START,675054001n,675091252n,10n**12n+1n,10n**30n,10n**200n];
      for(const n of cases){
        show(n);
        if(document.documentElement.scrollWidth>innerWidth)fail.push(['page',innerWidth,String(n).length]);
        for(const el of document.querySelectorAll('main,header,nav,footer,button,form,.entry,section,.mode,.stats,details,dl,dd,figure,.barline,.focus,.strip,.mode,.row,.options,.marks,.length,.line,.links,.controls,#bars,#n,h1,h2,h3')){
          const b=el.getBoundingClientRect();
          if(b.right>innerWidth+1||b.left< -1||el.scrollWidth>el.clientWidth+1)
            fail.push([String(n).length,el.tagName,el.id,el.className,el.clientWidth,el.scrollWidth]);
        }
        const frame=$('plot').getBoundingClientRect();
        const boxes=[...$('curve').querySelectorAll('text')].map(el=>el.getBoundingClientRect());
        if(boxes.some(b=>b.left<frame.left-1||b.right>frame.right+1||b.bottom>frame.bottom+1||b.top<frame.top-1))fail.push(['chart',String(n).length]);
        for(let i=0;i<boxes.length;i++)for(let j=0;j<i;j++){
          const a=boxes[i],b=boxes[j];
          if(a.left<b.right&&a.right>b.left&&a.top<b.bottom&&a.bottom>b.top)fail.push(['overlap',n.toString().length,i,j]);
        }
        if([...$('strip').children].filter(x=>x.getBoundingClientRect().width>0).length!==(innerWidth<=490?7:13))fail.push(['strip',innerWidth]);
      }
      return fail;
    });
    assert.deepEqual(issues,[],'layout at '+width+' '+JSON.stringify(issues.slice(0,9)));
  }
  assert.deepEqual(errors,[]);
  assert.deepEqual(requests,[]);
  console.log(JSON.stringify({protocol,offline:true,links:links.length,rows:readings.length,levels:chart.length,
    midpoint:chart[8],probes:data.length,ranks:ranks.length,rejected:invalid.length+badRanks.length,
    sizes,layoutsPerSize:6,errors,requests},null,2));
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
