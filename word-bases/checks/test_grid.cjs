// Offline reader. Compare the rendered outputs with the supplied tables and exact signs.
'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {pathToFileURL,fileURLToPath}=require('node:url');
const {chromium}=require('playwright');
const root=path.resolve(__dirname,'..');
const read=name=>fs.readFileSync(path.join(root,'evidence',name+'.csv'),'utf8')
  .trim().split(/\r?\n/).slice(1).map(s=>s.split(','));
const lens=read('grid-lengths'),ranks=read('grid-switches'),numbers=read('grid-ordinals');
const sizes=[320,344,360,375,378,379,380,390,412,440,480,520,569,570,571,630,
  689,720,768,820,849,859,860,861,907,990,1024,1112,1180,1280,1440,1680];
const trillion=10n**12n+1n,start=675000001n;
function threshold(r){return 32768n*(r+2n)**3n+1n}
function adjacent(n,r,l,h,b){
 const q=r**r,p=(r+1n)**(r+1n),w=15n*(r+2n)**2n;
 const value=(a,s)=>q*((n-1n+s*w)*a*a+4n*a*b)-p*b*b;
 assert(0n<=l&&l<h&&h<=b);
 assert(value(l,1n)<0n&&value(l+1n,1n)>=0n);
 assert(value(h,-1n)>0n&&value(h-1n,-1n)<=0n);
}
function tick(n,r,m){
 const p=(n-1n)*(r+1n)**(r+1n),q=r**r;
 assert(m*m*q<=p&&(m+1n)**2n*q>p);
}
(async()=>{
 const browser=await chromium.launch({executablePath:process.env.BROWSER_BIN});
 try{
  const page=await browser.newPage({offline:true,locale:'zh-CN'});
  const errors=[],requests=[];
  page.on('pageerror',e=>errors.push(String(e)));
  page.on('request',r=>{if(!r.url().startsWith('file:'))requests.push(r.url())});
  page.on('console',m=>{if(m.type()==='error')errors.push(m.text())});
  await page.goto(pathToFileURL(path.join(root,'grid.html')).href);
  const protocol=await page.evaluate(()=>location.protocol);
  assert.equal(protocol,'file:');
  const links=await page.locator('a').evaluateAll(a=>a.map(e=>e.href));
  for(const url of links){
    assert(url.startsWith('file:'));
    const file=fileURLToPath(url);
    assert(!path.relative(root,file).startsWith('..')&&fs.statSync(file).isFile());
  }
  assert.equal(links.length,12);

  const opened=await page.evaluate(()=>({
    lens:lengths,ranks:switches,numbers:ordinals,
    rows:[...document.querySelectorAll('.records')].map(e=>e.children.length),
    label:$('answer').textContent,decision:$('decision').textContent,
    early:$('early').textContent,count:$('counter').textContent,
    chosen:String(chosen),cells:$('period').children.length
  }));
  assert.deepEqual(opened,{lens,ranks,numbers,rows:[24,24,23],
   label:'2 个网格点',decision:'非零格数 · 52 格',early:'前 113 次',count:'5,810,954 次例外',
   chosen:'28095742320404421082979',cells:27});
  const presets=await page.evaluate(()=>{
    const out=[];
    for(const id of ['regular','square','triple','border','resolved']){
      $(id).click();
      out.push([$('answer').textContent,$('decision').textContent,
                [...$('tiles').children].map(el=>el.className||'.').join(' ')]);
    }
    return out;
  });
  assert.deepEqual(presets,[
    ['2 个网格点','非零格数 · 52 格','. hit hit .'],
    ['2 个网格点','非零格数 · 4 格','hit hit . .'],
    ['3 个网格点','非零格数 · 4 格','hit hit hit .'],
    ['1 至 2 个网格点','非零格数 · 33 或 34 格','. maybe hit .'],
    ['0 至 23 个网格点','非零格数 · 310 格','maybe maybe maybe .']]);
  await page.click('#regular');
  const tiles=[];
  for(let i=0;i<4;i++){
    const btn=page.locator('#tiles button').nth(i);await btn.click();
    assert.equal(await btn.getAttribute('aria-pressed'),'true');
    tiles.push([await page.inputValue('#weight'),await page.textContent('#decision')]);
  }
  for(let i=0;i<4;i++)assert.deepEqual(tiles[i],[(11716268+i)+'/1000000000000','非零格数 · '+(i?52:51)+' 格']);
  await page.fill('#rank','309');await page.fill('#length','10^12+1');
  await page.fill('#weight','29/1000000');await page.press('#weight','Enter');
  assert.equal(await page.textContent('#decision'),'非零格数 · 310 格');
  await page.fill('#ordinal','7');await page.press('#ordinal','Enter');
  assert.equal(await page.textContent('#found'),'675,040,004');
  await page.click('#go');assert.equal(await page.inputValue('#length'),'675040004');
  await page.click('#previous');assert.equal(await page.inputValue('#length'),'675040003');
  await page.click('#next');assert.equal(await page.inputValue('#length'),'675040004');
  const tables=await page.evaluate(()=>{
   const s=[...$('switchList').children].map(btn=>{
     btn.click();
     const {r,lo,hi,base,m,separated,may,sure,last,low,high}=current;
     return [r,lo,hi,base,m,Number(separated),may,sure,last,low,high].map(String);
   });
   const l=[...$('lengthList').children].map(btn=>{
     btn.click();
     const {n,m,left,may,last,low}=current,c=count(n);
     return [n,m,left,may,last,low,c,c?nth(c):'',nth(c+1n),residual(n)].map(String);
   });
   const o=[...$('ordinalList').children].map(btn=>{
     btn.click();
     const k=BigInt($('ordinal').value);
     return [k,chosen,count(chosen-1n),count(chosen),current.m].map(String);
   });
   return {s,l,o};
  });
  assert.deepEqual(tables,{s:ranks,l:lens,o:numbers});
  const cells=await page.evaluate(()=>{
    $('square').click();
    const out=[];
    for(const btn of $('period').children){
     btn.click();
     const m=slot,[a,b]=block(m);
     const vals=[];
     for(const name of ['first','last','beyond']){
       $(name).click();vals.push(String(current.n),String(current.low));
     }
     out.push([m,a,b,...vals].map(String));
    }
    return out;
  });
  for(const row of cells){
    const [m,a,b]=row.map(BigInt);
    assert.equal(a,4n*m*m/27n+1n);assert.equal(b,(4n*m*m+65n)/27n+1n);
    assert.deepEqual(row.slice(3),[a+1n,3n,b,3n,b+1n,2n].map(String));
  }
  const invalid={
    length:['','0','1','-12','2e8','10^200+1','1/3','10^201','<b>12</b>'],
    rank:['','0','1','4097','-1','4.5','1e1'],
    weight:['0','0/1','1/0','-0.2','1e-4','1.2.5','1/2/3','NaN','9'.repeat(221),'0.'+'1'.repeat(220)],
    ordinal:['','0','-1','2.2','10^99+1','10^100']
  };
  const rejected=await page.evaluate(spec=>{
    let cases=0;
    for(const [id,list] of Object.entries(spec)){
      for(const v of list){
        $('regular').click();$(id).value=v;
        $(id==='ordinal'?'find':'apply').click();
        if($(id).getAttribute('aria-invalid')!=='true')throw Error('accepted '+id+' '+v);
        if($('answer').textContent!=='2 个网格点')throw Error('lost result');
        cases++;
      }
    }
    $('ordinal').value='10^12';find();return cases;
  },invalid);
  const brackets=await page.evaluate(()=>{
    const out=[];
    for(const r of [...Array.from({length:255},(_,i)=>BigInt(i+2)),309n,310n,512n,1024n,2048n,4096n]){
      const n=size(r),t=model(n,r);
      out.push([n,r,t.lo,t.hi,t.base,t.m].map(String));
    }
    return out;
  });
  for(const row of brackets){
    const [n,r,l,h,b,m]=row.map(BigInt);assert.equal(threshold(r),n);
    adjacent(n,r,l,h,b);tick(n,r,m);
  }
  const probes=await page.evaluate(()=>{
    const out=[];
    for(let i=1n;i<=4096n;i++){
      const k=i<=512n?i:10n**(i%97n+1n)+i,n=nth(k),m=root(27n*(n-1n)/4n);
      out.push([k,n,count(n-1n),count(n),m,residual(n)].map(String));
    }
    return out;
  });
  for(const row of probes){
    const [k,n,before,through,m,d]=row.map(BigInt);
    assert.equal(before+1n,k);assert.equal(through,k);
    tick(n,2n,m);
    const rem=27n*(n-1n)-4n*m*m;
    assert(rem>0n&&rem<=65n);
    const s=10n**12n,t=27n*(k+155000n)*s-d,w=27n*(n-1n)*(31n*s)**2n;
    assert((t-1n)**2n<w&&w<=t*t);
  }
  const totals=await page.evaluate(()=>{
    let trials=0,triples=0;
    for(let i=0n;i<8192n;i++){
      const n=START+i,t=model(n,2n);
      const a=27n*(n-1n)-4n*t.m**2n;
      if(a>0n&&a<=65n)triples++;
      if(t.low!==t.high||t.low!==(a>0n&&a<=65n?3n:2n)||count(n)!==BigInt(triples))throw Error('running count');
      for(let j=t.m-3n;j<=t.m;j++){
        const first=t.test(j,t.N),after=27n*t.N<=4n*(j+2n)**2n+65n;
        if(first.lower!==first.upper||first.lower!==(after?4n:3n))throw Error('mesh');
        trials++;
      }
    }
    return {trials,triples};
  });
  assert.deepEqual(totals,{trials:32768,triples:2});
  for(const width of sizes){
    await page.setViewportSize({width,height:980});
    const issues=await page.evaluate(()=>{
      for(const el of document.querySelectorAll('details'))el.open=true;
      $('ordinal').value='10^99';find();
      const fail=[];
      for(const [n,r,w] of [[2n,2n],[START,2n],[START+1n,2n],[EX,50n],[EX,32n],
         [EX,309n,'29/1000000'],[10n**30n,4096n],[MAX,2n,'1/'+'1'+'0'.repeat(120)]]){
        show(n,r,w,false);
        if(document.documentElement.scrollWidth>innerWidth)fail.push(['page',String(n).length]);
        for(const e of document.querySelectorAll('main,header,nav,section,article,footer,h1,h2,p,.fields,.hero,.stat,.pair,.frame,.tiles,.ends,.actions,.stats,.note,.big,.period,button,figure,summary,.records,label,dt,dd')){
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
    lengths:lens.length,intervals:ranks.length,ordinals:numbers.length,
    probes:probes.length,brackets:brackets.length,cells:cells.length,
    ...totals,presets,tiles,rejected,sizes,layoutsPerSize:8,errors,requests},null,2));
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
