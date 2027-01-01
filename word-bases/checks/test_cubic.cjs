// Compare the file reader with direct cube inequalities and integer branch tests.
'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {pathToFileURL,fileURLToPath}=require('node:url');
const {chromium}=require('playwright');
const root=path.resolve(__dirname,'..');
const read=name=>fs.readFileSync(path.join(root,'evidence',name+'.csv'),'utf8')
  .trim().split(/\r?\n/).slice(1).map(s=>s.split(','));
const lengths=read('cubic-lengths'),intervals=read('cubic-switches');
const sizes=[320,344,360,375,390,412,440,480,520,570,630,680,689,690,691,720,
  768,820,849,850,851,907,990,1024,1112,1180,1280,1440,1680];
const trillion=10n**12n+1n;
function threshold(k){return 32768n*(k+2n)**3n+1n}
function inverse(n){
 let x=0n;
 for(let d=1n<<224n;d;d>>=1n)if((x+d)**3n<=n-1n)x+=d;
 return x/32n>2n?x/32n-2n:0n;
}
function compare(num,den,r){
 if(r===1n)return num<0n?-1n:num*num-4n*num*den-8n*den*den;
 return num*r**r-den*(r+1n)**(r+1n);
}
function trial(n,r,a,b){
 const s=2n*(n-1n)*a*a,q=2n*b*b;
 let before=false,after=false;
 for(const e of [q/2n,102n*(r+2n)*a*b]){
   const strict=e===q/2n?0n:1n;
   if(compare(s+e,q,r)<=-strict)before=true;
   if(compare(s-e,q,r)>= strict)after=true;
 }
 assert(!(before&&after));
 return before?-1:after?1:0;
}
function adjacent(n,r,l,h,b){
 assert(l>0n&&l<h&&h<b);
 assert.equal(trial(n,r,l,b),-1);
 assert.equal(trial(n,r,h,b),1);
 assert(trial(n,r,l+1n,b)>=0&&trial(n,r,h-1n,b)<=0);
}
function decimal(s){
 const [a,b='']=s.split('.');
 return [BigInt(a+b),10n**BigInt(b.length)];
}

(async()=>{
 const browser=await chromium.launch({executablePath:process.env.BROWSER_BIN});
 try{
  const page=await browser.newPage({offline:true,locale:'zh-CN'});
  const errors=[],requests=[];
  page.on('pageerror',e=>errors.push(String(e)));
  page.on('request',r=>{if(!r.url().startsWith('file:'))requests.push(r.url())});
  page.on('console',m=>{if(m.type()==='error')errors.push(m.text())});
  await page.goto(pathToFileURL(path.join(root,'cubic.html')).href);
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
    data:[...lengths],bands:[...intervals],
    rows:document.querySelectorAll('#lengthList button').length,
    marks:document.querySelectorAll('#switchList button').length,
    sites:$('answer').textContent,grade:$('prefix').textContent,x:$('scaled').textContent
  }));
  assert.deepEqual(opened,{data:lengths,bands:intervals,rows:24,marks:22,
    sites:'311 格',grade:'前 310 次',x:'841.78318225'});
  const transitions=await page.evaluate(()=>{
    const list=[];
    for(const id of ['openCase','centerCase','firstCase','shortCase','goFirst','closeCase']){
      $(id).click();
      list.push([$('answer').textContent,$('prefix').textContent,$('viewer').hidden]);
    }
    return list;
  });
  assert.deepEqual(transitions,[['310 或 311 格','前 310 次',false],
   ['311 格','前 310 次',false],['2 格','前 1 次',false],
   ['至少 2 格','暂未达到',true],['2 格','前 1 次',false],['311 格','前 310 次',false]]);
  await page.fill('#length','10^12+1');await page.fill('#weight','58027/2000000000');
  await page.press('#weight','Enter');
  assert.equal(await page.textContent('#answer'),'311 格');
  await page.click('#back');assert.equal(await page.inputValue('#rank'),'309');
  await page.click('#forward');await page.fill('#rank','101');await page.press('#rank','Enter');
  assert.match(await page.textContent('#windowTitle'),/100 和第 101/);
  await page.click('#middle');assert.equal(await page.textContent('#answer'),'102 格');
  await page.click('#toBand');assert.equal(await page.textContent('#answer'),'102 或 103 格');
  await page.click('#rightCard button');assert.equal(await page.textContent('#answer'),'102 格');
  await page.click('#leftCard button');assert.equal(await page.textContent('#answer'),'102 格');
  await page.fill('#goal','310');await page.press('#goal','Enter');
  assert.equal(await page.textContent('#need'),'995,207,675,905 格');
  await page.click('#oneLess');assert.equal(await page.textContent('#prefix'),'前 309 次');
  await page.click('#atBound');assert.equal(await page.textContent('#prefix'),'前 310 次');
  const sampled=await page.evaluate(()=>{
    const nums=[...$('lengthList').children].map(btn=>{
     btn.click();return [String(current.n),String(current.k)];
    });
    const ranges=[...$('switchList').children].map(btn=>{
     btn.click();return [String(view.r),String(view.to),String(view.right.hi),String(view.base),
                        String(current.c.low),String(current.c.high)];
    });
    return {nums,ranges};
  });
  assert.deepEqual(sampled.nums,lengths.map(([n,,k])=>[n,k]));
  assert.deepEqual(sampled.ranges,intervals.map(row=>[...row.slice(0,5),row[4]]));
  for(const [r,l,h,b] of intervals)adjacent(trillion,...[r,l,h,b].map(BigInt));
  const invalid={
    length:['','0','1','-12','2e8','10^200+1','1/3','10^201','<b>12</b>'],
    weight:['','0','0/1','1/0','-0.2','1e-4','1.2.5','1/2/3','NaN','9'.repeat(221),'0.'+'1'.repeat(220)],
    goal:['','0','-1','2.2','10^64+1','10^65'],
    rank:['','0','311','-1','4.5','1e1']
  };
  const rejected=await page.evaluate(spec=>{
    let count=0;
    for(const [field,cases] of Object.entries(spec)){
      for(const item of cases){
        $('closeCase').click();
        $(field).value=item;
        $(({goal:'inverse',rank:'jump'})[field]||'apply').click();
        if($(field).getAttribute('aria-invalid')!=='true')throw Error(field+' '+item);
        if($('answer').textContent!=='311 格')throw Error('previous result changed');
        count++;
      }
    }
    $('goal').value='310';goal();
    $('closeCase').click();return count;
  },invalid);
  const probes=await page.evaluate(()=>{
    const rows=[];
    for(let i=1n;i<=1024n;i++){
      const k=i%2n?i:10n**(i%63n+1n)+i;
      for(const n of [size(k)-1n,size(k),size(k)+1n,10n**(i%195n+3n)+714n*i]){
        rows.push([String(n),String(prefix(n))]);
      }
    }
    return rows;
  });
  for(const [n,k] of probes)assert.equal(BigInt(k),inverse(BigInt(n)));
  const brackets=await page.evaluate(()=>{
    const out=[];
    for(const r of [...Array.from({length:256},(_,i)=>i+1),309,310,512,1024,2048,4096]){
     const n=size(BigInt(r)),b=bracket(n,r);
     out.push([n,r,b.lo,b.hi,b.base].map(String));
    }
    return out;
  });
  for(const values of brackets){
    const [n,r,l,h,b]=values.map(BigInt);
    assert.equal(threshold(r),n);
    adjacent(n,r,l,h,b);
  }
  const sweep=await page.evaluate(()=>{
    $('closeCase').click();
    const out=[];
    for(let i=0;i<=1000;i++){
      $('slide').value=String(i);$('slide').dispatchEvent(new Event('input'));
      out.push([$('weight').value,String(current.c.low),String(current.c.high)]);
    }
    return out;
  });
  const modes=new Set();
  for(const [w,l,h] of sweep){
    const [a,b]=decimal(w),left=trial(trillion,309n,a,b),right=trial(trillion,310n,a,b);
    assert.equal(Number(l),right===1?312:left===1?311:310);
    const x4=4n*(trillion-1n)*a*a,p=311n**311n,q=310n**310n;
    const delta=x4*q-4n*b*b*p;
    const plateau=2n*b*b*q<=delta&&delta<=3n*b*b*q;
    assert.equal(Number(h),left===-1?310:right===-1?311:plateau?312:Number(trillion));
    modes.add(l+'..'+h);
  }
  const scenarios=await page.evaluate(()=>{
    const out=[];
    for(const [n,z] of [[884737n,'0.00263'],[10n**18n+1n,'1'],[2n,'1'],[10n**12n+1n,'0.0000290135']]){
      show(n,z);out.push([$('answer').textContent,String(current.c.edge),String(current.c.stop)]);
    }
    return out;
  });
  assert.deepEqual(scenarios,[['3 格','true','1'],['至少 4,098 格','false','4096'],
    ['2 格','false','0'],['311 格','false','310']]);
  for(const width of sizes){
    await page.setViewportSize({width,height:950});
    const issues=await page.evaluate(()=>{
      $('method').open=$('lengthRows').open=$('switchRows').open=true;
      $('goal').value='10^64';goal();
      const failed=[];
      for(const [n,w] of [[4n,'1'],[884737n,'0.002'],[10n**12n+1n,'0.000029'],
         [10n**12n+1n,'0.0000290135'],[10n**18n+1n,'0.00000001'],
         [10n**200n,'1/'+'1'+'0'.repeat(120)]]){
        show(n,w);
        if(document.documentElement.scrollWidth>innerWidth)failed.push(['page',String(n).length]);
        for(const el of document.querySelectorAll('main,header,footer,h1,h2,.flow,.query,.panel,button,nav,.pair,article,.note,.records,.jump,.ends,#answer,#safe,#need,.result,.value,.bound,.exact,summary,.topline,.legend,figure,label')){
         if(!el.getClientRects().length)continue;
         const b=el.getBoundingClientRect();
         if(b.left< -1||b.right>innerWidth+1||el.scrollWidth>el.clientWidth+1)
           failed.push([String(n).length,el.id||el.className,el.tagName,el.clientWidth,el.scrollWidth]);
        }
        if(!current.c.stop)continue;
        const bar=$('bar').getBoundingClientRect();
        for(const id of ['pre','safe','post']){
          if($(id).hidden)continue;
          const t=$(id).getBoundingClientRect();
          if(t.left<bar.left-1||t.right>bar.right+1)failed.push(['plot',id]);
        }
      }
      return failed;
    });
    assert.deepEqual(issues,[],'layout '+width+': '+JSON.stringify(issues.slice(0,9)));
  }
  assert.deepEqual(errors,[]);assert.deepEqual(requests,[]);
  console.log(JSON.stringify({protocol,offline:true,links:links.length,
    lengths:lengths.length,intervals:intervals.length,probes:probes.length,
    brackets:brackets.length,slider:sweep.length,bounds:[...modes],scenarios,rejected,
    sizes,layoutsPerSize:6,errors,requests},null,2));
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
