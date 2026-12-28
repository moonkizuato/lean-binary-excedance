const fs=require('fs'),path=require('path'),assert=require('assert/strict'),{pathToFileURL}=require('url'),{chromium}=require("playwright");
(async()=>{
const errors=[], requests=[];
const root=path.resolve(__dirname,'..');
const executablePath=process.env.BROWSER_BIN;
const browser=await chromium.launch({...(executablePath ? {executablePath} : {}),headless:true,
 args:['--disable-background-networking','--disable-component-update','--no-first-run','--disable-default-apps']});
try{
 const page=await browser.newPage({viewport:{width:1380,height:985},locale:"zh-CN",offline:true});
 page.on('pageerror',e=>errors.push(String(e)));page.on('request',r=>{if(!r.url().startsWith('file:'))requests.push(r.url())});page.on('console',m=>{if(m.type()==='error')errors.push(m.text())});
 await page.goto(pathToFileURL(path.join(root,'index.html')).href);
 assert.equal(await page.locator('.entry').count(),21);
 let stats=await page.evaluate(()=>{
  const r=[];
  for(let [n,arr] of Object.entries(DB)){
   for(let w of arr){
    const res=evalFamily(w.map(BigInt));
    if(!res.unit||res.G!==(n==='3'?24n:3456n))throw Error("G");
    r.push([w,res.dt.toString(),res.db.toString()]);
   }
  }
  for(let m of ['5','6','7','10']){
   $('mode').value=m;
   for(let i=0;i<=40;i++){
    $('t').value=i;$('u').value=40-i;generate();
    if(!evalFamily(made).unit||made.length!==Number(m))throw Error("generator");
    if(Number(m)<10&&!made.every(x=>weight(x)===Number(m)-1))throw Error("uniform");
   }
  }
  $('mode').value='5';$('t').value=2;generate();
  return r;
 });
 const expected=[];
 for(const n of [3,4]){
  const csv=fs.readFileSync(path.join(root,'evidence','bases'+n+'.csv'),'utf8');
  for(const line of csv.trim().split(/\r?\n/).slice(1)){
   const a=line.split(',');
   expected.push([a.slice(1,n+1).map(Number),a.at(-2),a.at(-1)]);
  }
 }
 assert.deepEqual(stats,expected);
 assert.equal(stats.length,146);
 const grid=fs.readFileSync(path.join(root,'evidence','profiles.csv'),'utf8').trim().split(/\r?\n/).slice(1).map(line=>line.split(','));
 await page.evaluate(()=>{
   window.auditSeries=(p,collect=false)=>{
     const cases=buildSeries(p),r=p.m;
     const fail=msg=>{throw Error(msg+" for "+p.b.join(','))};
     const sig=w=>w.map(String).sort().join(' ');
     if(cases[0].w.join(' ')!==p.base.join(' '))fail('first case');
     const kind=p.cuts.every(a=>a.length<=2)?1:p.cuts[0].join(',')==='1,2,2'&&p.cuts.slice(1).every(a=>a.length<=2)?6:7;
     if(p.kind!==kind||(kind===7?cases.length<7:cases.length!==kind))fail('wrong classification');
     const all=new Set(),seenMasks=new Set(),signatures=[];
     let width=0,alignedExamples=0;
     for(const [i,{w,mask,width:n}] of cases.entries()){
       if(n<width||n>r+(i>=7?5:[0,1,1,1,2,3,5][i]))fail('threshold');
       width=n;
       const k=sig(w);
       const aligned=differsByRun(w);
       if(aligned)alignedExamples++;
       if(collect){
         const trailing=w.map(x=>Number((x+1n)&(-x-1n)).toString(2).length-1);
         if((new Set(trailing).size===w.length)!==aligned || trailing.some((x,j)=>x!==finalOnes(w[j])))fail('wrong final runs');
       }
       if(all.has(k))fail('duplicate set');
       all.add(k);
       if(collect)signatures.push(w.map(Number).sort((a,b)=>a-b).join(' '));
       if(!evalFamily(w).unit||w.some((x,j)=>weight(x)!==p.b[j])||
          Math.max(...w.map(x=>bits(x).length))!==n)fail('wrong basis or length');
       if(mask>=0){
          if(w.join(' ')!==modified(p,mask).join(' '))fail('switch lost');
          seenMasks.add(mask);
       }
     }
     if(!alignedExamples||alignedExamples>p.A||cases.length-alignedExamples<Math.max(0,cases.length-p.A))fail('aligned lower bound');
     if(seenMasks.size!==2**p.changes.length)fail('missing mask');
     if(r===3||r===4){
       const rows=DB[r].filter(w=>w.map(x=>weight(BigInt(x))).sort((a,b)=>a-b).join()==p.b.join());
       const catalogue=new Set(rows.map(sig));
       if([...all].some(v=>!catalogue.has(v)))fail('missing catalogue member');
       if((kind<7||r===3)&&all.size!==catalogue.size)fail('wrong exact count');
     }
     if(collect)return {size:cases.length,signature:signatures.sort().join('\n'),lengths:cases.slice(0,7).map(c=>c.width).join(' ')};
     return cases.length;
   };
 });
 // Multiplicity certificates and the independent density tables.
 const markerTable=fs.readFileSync(path.join(root,'evidence','rays.csv'),'utf8').trim().split(/\r?\n/).slice(1)
   .map(t=>t.split(',')).map(([n,b,r,s,w,d])=>[b.split(' ').map(Number),+r,+s,w.split(' ').map(Number),+d]);
 const packing=fs.readFileSync(path.join(root,'evidence','packing.csv'),'utf8').trim().split(/\r?\n/).slice(1)
   .map(t=>t.split(',').map(Number));
 assert.equal(markerTable.length,47);
 await page.evaluate(({markerTable,packing})=>{
   if(JSON.stringify(raySeeds)!==JSON.stringify(markerTable.map(r=>r.slice(0,4)))||
      JSON.stringify(shareTable)!==JSON.stringify(packing))throw Error('certificate tables');
   for(const [p,r,s,w,d] of markerTable)for(const t of [0,1,2,35]){
     const a=[(1n<<BigInt(t+s))+BigInt(r),...w.map(BigInt)];
     if(evalFamily(a).db!==BigInt(d)||a.map(weight).sort((a,b)=>a-b).join()!=p.join())throw Error('marker');
   }
   for(let n=1;n<=20;n++){
     $('shareN').value=n;drawShare();
     const row=packing[n-1];
     if($('shareAt').value!==String(n)||row[1]!==row[2]+row[4]+row[5])throw Error('share '+n);
     if([...$('shareCounts').querySelectorAll('b')].map(el=>el.textContent.replaceAll(',','')).join()!=[row[4],row[2],row[5]].join())throw Error('bar chart');
   }
   window.statusCounts=packing.slice(0,12).map(([m])=>({m,finite:0,infinite:0,open:0,parameters:[0,0,0,0,0]}));
   window.auditRay=b=>{
     const {score,spans,result}=rayPlan(b);
     const row=window.statusCounts[b.length-1];
     row[result]++;row.parameters[score]++;
     if(!score)return;
     const w=rayWords(b,spans,Array.from({length:score},(_,j)=>j+1));
     if(!evalFamily(w).unit||w.map(weight).sort((a,b)=>a-b).join()!=b.join())throw Error('insertion '+b);
   };
 },{markerTable,packing});
 const profiles=await page.evaluate(rows=>{
   const shape=[0,1,2,5,14,42,132,429,1430,4862,16796,58786,208012];
   const rigid=[0,1,2,3,5,8,13,21,34,55,89,144,233];
   let variants=0, singles=0, six=0, examples=0;
   const signatures=[];
   for(const [arity,weights,single,canonical,indices,alt,num,A] of rows){
      const p=classifyWeights(weights.split(' ').map(Number).reverse());
      window.auditRay(p.b);
      if(p.error||p.m!==+arity||p.C!==shape[p.m]||p.F!==rigid[p.m]||p.A!==+A||
         p.b.join(' ')!==weights||p.base.join(' ')!==canonical||(!p.changes.length)!==!!+single||
         p.changes.map(e=>e.index).join(' ')!==indices||p.changes.map(e=>e.value).join(' ')!==alt||
         2**p.changes.length!==+num)throw Error('profile mismatch '+weights);
      const sets=new Set();
      for(let mask=0;mask<+num;mask++){
         const w=modified(p,mask);
         const res=evalFamily(w);
         if(!res.unit||w.some((x,j)=>weight(x)!==p.b[j]||bits(x).length>p.m+1))throw Error('profile determinant '+weights);
         sets.add(w.map(String).sort().join(' '));variants++;
      }
      if(sets.size!==+num)throw Error('duplicate sets');
      const checked=auditSeries(p,true);
      signatures.push([String(p.m),weights,p.kind===7?'7+':String(p.kind),String(checked.size),checked.lengths,checked.signature]);
      singles+=+single;examples+=checked.size;six+=+(p.kind===6);
   }
   for(let m=1;m<=12;m++){
      const p=classifyWeights(Array(m).fill(m-1));
      if(p.C!==shape[m]||p.F!==rigid[m]||p.A!==1)throw Error('count constants');
      if(m>=3 && !modified(p,1).some(x=>bits(x).length===m+1))throw Error('sharpness');
   }
   return {feasible:rows.length,rigid:singles,variants,six,examples,signatures};
 },grid);
 const digest=s=>require('node:crypto').createHash('sha256').update(s,'ascii').digest('hex');
 const table=fs.readFileSync(path.join(root,'evidence','thresholds.csv'),'utf8').trim().split(/\r?\n/).slice(1);
 assert.equal(table.length,profiles.signatures.length);
 profiles.signatures.forEach((a,i)=>{
   a[5]=digest(a[5]);
   assert.equal(a.join(','),table[i]);
 });
 delete profiles.signatures;
 assert.equal(profiles.examples,21488);
 assert.deepEqual([profiles.feasible,profiles.rigid,profiles.variants,profiles.six],[2055,87,4449,20]);
 await page.click('[data-w="1,2,2,5,5,5"]');
 assert.equal(await page.locator('#prSwitch button').count(),2);
 assert.match(await page.locator('#prFigures').innerText(),/132/);
 assert.match(await page.locator('#prTitle').innerText(),/恰好 42 组解/);
 assert.equal(await page.locator("#prTotal").innerText(),'42');
 assert.equal(await page.locator("#prMain .runLabel").count(),6);
 assert.equal(await page.locator("#prMain .runLabel.shared").count(),0);
 assert.match(await page.locator("#prMain .runDetails").innerText(),/恰有 2 组.*40 组有重复尾长/);
 await page.click("#prPrev");
 assert.equal(await page.locator("#prAt").innerText(),'42');
 assert.equal(await page.locator("#prMain .runLabel.shared").count()>=2,true);
 await page.click("#prNext");
 assert.equal(await page.locator("#prAt").innerText(),'1');
 await page.fill("#prRange","20");
 assert.equal(await page.locator("#prAt").innerText(),'20');
 await page.click("#prReset");
 assert.equal(await page.locator("#prAt").innerText(),'1');
 await page.click('[data-w="1,2,2,3,5,5"]');
 assert.equal(await page.locator("#prTitle").innerText(),"恰好 6 组解");
 assert.equal(await page.locator("#prChoices button").count(),6);
 await page.locator("#prChoices button").last().click();
 assert.match(await page.locator("#prHint").innerText(),/全部解/);
 await page.click('[data-w="2,2,2"]');
 assert.equal(await page.locator("#prChoices button").count(),7);
 assert.deepEqual(await page.evaluate(()=>prCases.map(w=>w.width)),[3,4,4,4,5,6,8]);
 await page.locator("#prChoices button").last().click();
 assert.match(await page.locator("#prMain h3").innerText(),/最长 8 位/);
 await page.click('[data-w="1,2,2,5,5,5"]');

 assert.equal(await page.evaluate(()=>prWords.join(' ')),'2 5 3 55 47 31');
 await page.locator('#prSwitch button').first().click();
 await page.locator('#prSwitch button').last().click();
 assert.equal(await page.locator('#prMain .changed').count(),2);
 assert.equal(await page.evaluate(()=>prWords.join(' ')),'2 6 3 55 87 31');
 await page.click('#prEdit');
 assert.match(await page.locator('#show').innerText(),/6 行/);
 await page.click('[data-w="0,2,2,3,5,5"]');
 assert.equal(await page.locator('#prSwitch button').count(),0);
 assert.equal(await page.locator('#prTitle').innerText(),'解唯一');
 await page.click('[data-w="0,1,1"]');
 assert.match(await page.locator('#prMain').innerText(),/无解/);
 assert.equal(await page.isVisible('#prEdit'),false);
 for(const s of ['', '1 -1 2','<svg>','1 2 3 4 5 6 7 8 9 10 11 12 13']){
    await page.fill('#weightsInput',s);
    await page.click('#weightsForm button');
    assert.equal(await page.isVisible('#prEdit'),false);
    assert.equal(await page.locator('#prMain .warn').count(),1);
 }
 await page.fill('#weightsInput','5,2,1,2,5,5');
 await page.press('#weightsInput','Enter');
 assert.equal(await page.evaluate(()=>prWords.join(' ')),'2 5 3 55 47 31');
 await page.fill('#weightsInput', '2,2,2,5,5,5,8,8,8,11,11,11');
 await page.press('#weightsInput','Enter');
 assert.equal(await page.locator('#prSwitch button').count(),4);
 for(const button of await page.locator('#prSwitch button').all())await button.click();
 assert.equal(await page.locator('#prMain .changed').count(),4);
 assert.equal(await page.locator('#prTotal').innerText(),'2401');
 assert.equal(await page.evaluate(()=>prof.shownAligned),1);
 assert.match(await page.locator("#prMain .runDetails").innerText(),/2,400 组有重复尾长/);
 await page.click('#prMain summary');
 const sixData=fs.readFileSync(path.join(root,'evidence','exact-six.csv'),'utf8').trim()
   .split(/\r?\n/).slice(1).map(t=>t.split(','));
 assert.equal(sixData.length,195);
 const exactCounts=[];
 for(const [b,total,counts] of [
   ['1,2,2,5,5,5',42,[6,24,30,36,36,42]],
   ['1,2,2,4,5,5',48,[30,42,48,48,48,48]],
   ['2,2,2,5,5,5',49,[6,24,35,42,42,49]],
   ['2,2,2,4,5,5',56,[30,42,56,56,56,56]]
 ]){
    await page.click('[data-w="'+b+'"]');
    assert.equal(await page.locator('#prTitle').innerText(),'恰好 '+total+' 组解');
    assert.equal(await page.locator('#prTotal').innerText(),String(total));
    assert.equal(await page.locator('#extent').getAttribute('data-result'),'finite');
    assert.match(await page.locator('#prHint').innerText(),/全部解/);
    assert.equal(await page.locator('#prExamples button[aria-pressed=true]').count(),1);
    const csv=sixData.filter(r=>r[0]===b.replaceAll(',',' '));
    assert.equal(csv.length,total);
    const data=await page.evaluate(()=>{
        const sets=[];
        for(let j=0;j<prCases.length;j++){
          selectCase(j);
          const w=prWords.slice().sort((x,y)=>weight(x)-weight(y)||Number(x-y));
          if(!evalFamily(w).unit)throw Error('nonunit in complete list');
          const res=evalFamily(w);
          sets.push([w.join(' '),w.map(bits).join(' '),String(Math.max(...w.map(x=>bits(x).length))),
                     String(res.dt),String(res.db),String(+differsByRun(w))].join('|'));
        }
        return sets.sort();
    });
    assert.deepEqual(data,csv.map(r=>r.slice(2).join('|')).sort());
    assert.equal(new Set(data).size,total);
    const btns=await page.locator('#prLimits button').all();
    assert.equal(btns.length,6);
    for(const [i,button] of btns.entries()){
       assert.equal(await button.locator('strong').innerText(),String(counts[i]));
       await button.click();
       assert.equal(await page.locator('#prAt').innerText(),String(counts[i]));
       assert.equal(await button.getAttribute('aria-pressed'),'true');
    }
    exactCounts.push({b,total,counts});
 }
 await page.setViewportSize({width:320,height:810});
 assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),320);
 await page.setViewportSize({width:1380,height:985});
 const shortRows=fs.readFileSync(path.join(root,'evidence','short-lists.csv'),'utf8').trim().split(/\r?\n/).slice(1);
 assert.equal(shortRows.length,25972);
 const shortChecks=await page.evaluate((rows)=>{
   let idx=0;
   const tested=[];
   for(let m=1;m<=20;m++){
     const count=shortCount[m];
     if(m>=2&&shareTable[m-1][2]!==3*2**(m-2)-1+3*(m%3===1))throw Error("closed form");
     const sample=m<=9?Array.from({length:count},(_,k)=>k):[0,shortCount[m-1]-1,shortCount[m-1],shortCount[m-1]+shortCount[m-2]-1,shortCount[m-1]+shortCount[m-2],Math.trunc(count/2),count-2,count-1];
     const seen=new Set(),profiles=new Set();
     for(const k of sample){
       const row=shortAt(m,k),weights=row.map(weight).sort((a,b)=>a-b);
       const key=row.map(Number).sort((a,b)=>a-b).join(" ");
       if(seen.has(key)||row.length!==m||!evalFamily(row).unit||rayPlan(weights).result!=="finite"||
          row.some(x=>bits(x).length>m+5))throw Error("short witness "+m+" / "+k);
       if(m>=5&&m<=9){
         const sorted=row.slice().sort((a,b)=>Number(a-b)),unit=evalFamily(sorted);
         const expected=[m,k+1,key,weights.join(" "),Math.max(...row.map(x=>bits(x).length)),unit.dt,unit.db].join();
         if(rows[idx++]!==expected)throw Error('short CSV '+m+' / '+k);
       }
       seen.add(key);profiles.add(weights.join(" "));
     }
     if(m<=9&&profiles.size!==shareTable[m-1][2])throw Error("missing shape");
     tested.push([m,count,seen.size,profiles.size]);
   }
   if(idx!==rows.length)throw Error('unvisited short row');
   return tested;
 },shortRows);
 assert.deepEqual(shortChecks.slice(4,9).map(r=>r[1]),[176,546,2672,5858,16720]);
 assert.deepEqual(shortChecks[7],[8,5858,5858,191]);
 assert.deepEqual(shortChecks[8],[9,16720,16720,383]);
 assert.equal(shortChecks[19][1],3339848962);
 const capChecks=await page.evaluate(()=>{
   const info=[];
   for(let m=1;m<=20;m++){
     const counts=[];
     const lens=m<10?Array.from({length:shortCount[m]},(_,k)=>Math.max(...shortAt(m,k).map(x=>bits(x).length))):[];
     for(let j=0;j<7;j++){
       const L=m-1+j,sz=fitted(m,L).count;
       const ranks=[];
       if(m<10)lens.forEach((v,k)=>{if(v<=L)ranks.push(k)});
       const ix=m<10?ranks.keys():[0,Math.floor(sz/2),sz-1];
       if(m<10&&sz!==ranks.length)throw Error('filtered count');
       let previous=-1;
       for(const k of ix){
         const r=rankUnder(m,L,k);
         if(r<=previous||r>=shortCount[m]||(m<10?r!==ranks[k]:shortAt(m,r).some(x=>bits(x).length>L)))throw Error('filtered index');
         previous=r;
       }
       counts.push(sz);
     }
     if(counts[6]!==shortCount[m]||counts.some((v,i)=>!v||i>0&&v<counts[i-1]))throw Error('cutoff order');
     info.push(counts);
   }
   if(capTicks.join()!=='1265,3795,5247,5940,6237,6318,6561')throw Error('boundary law');
   return info;
 });
 assert.deepEqual(capChecks[8],[3562,10394,13700,15192,15998,16174,16720]);
 for(const n of [1,9,20]){
   await page.evaluate(n=>{$('shareN').value=String(n);$('shareN').dispatchEvent(new Event('input'))},n);
   for(const j of [0,2,6]){
     const el=page.locator('.cutChoice').nth(j);
     await el.click();
     assert.equal(await el.getAttribute('aria-pressed'),'true');
     const c=capChecks[n-1][j];
     if(c>1)await page.click('#shortLast');
     assert.equal(await page.inputValue('#shortIndex'),String(c));
     assert(await page.evaluate(L=>shortCurrent.every(x=>bits(x).length<=L),n-1+j));
   }
 }
 for(const n of [8,9,12,20,7]){
   await page.evaluate(n=>{$('shareN').value=String(n);$('shareN').dispatchEvent(new Event('input'))},n);
   await page.click('#shortLast');
   assert.equal((await page.locator('#shortSummary').innerText()).includes('名单完整'),n<=9);
   assert.equal(await page.inputValue('#shortIndex'),String(shortChecks[n-1][1]));
   assert.equal(await page.isVisible('#shortEdit'),n<=12);
   await page.click('#shortPrev');await page.click('#shortNext');
   assert.match(await page.locator('#shortDet').innerText(),/det T = -?1.+det B = -?1/);
 }
 await page.fill('#shortIndex','546');await page.locator('#shortIndex').blur();
 assert.equal(await page.inputValue('#shortIndex'),'546');
 await page.click('#shortEdit');assert.match(await page.locator('#show').innerText(),/7 行/);
 const extraProfiles=process.argv.includes('--all-profiles') ? await page.evaluate(()=>{
   // Traverse each feasible sorted list from arity nine through the UI limit.
   // Check the total counts and then every independent combination of edits.
   const results=[];
   for(let m=9;m<=12;m++){
     let feasible=0,unique=0,variants=0,aligned=0,six=0,examples=0;
     const b=[];
     const factorial=k=>k===0?1:k*factorial(k-1);
     function visit(i,low){
       if(i<m){
         for(let t=Math.max(i,low);t<m;t++){b[i]=t;visit(i+1,t)}
         return;
       }
       const p=classifyWeights(b);
       if(p.error)throw Error('rejected '+b);
       window.auditRay(p.b);
       feasible++;examples+=auditSeries(p);six+=+(p.kind===6);aligned+=p.A;if(!p.changes.length)unique++;
       const seen=new Set();
       for(let mask=0;mask<(1<<p.changes.length);mask++){
          const w=modified(p,mask),u=evalFamily(w);
          if(!u.unit||w.some((x,j)=>weight(x)!==b[j]||bits(x).length>m+1))throw Error('nonunit '+b+'/'+mask);
          const key=w.map(String).sort().join(' ');
          if(seen.has(key))throw Error('duplicate '+b+'/'+mask);
          seen.add(key);variants++;
       }
     }
     visit(0,0);
     const target=classifyWeights(Array(m).fill(m-1));
     if(feasible!==target.C||unique!==target.F||aligned!==factorial(m)||six!==target.S)throw Error('wrong census '+m);
     results.push({m,feasible,unique,variants,aligned,six,examples});
   }
   return results;
 }):null;
 if(extraProfiles){
   assert.deepEqual(extraProfiles.map(p=>p.examples),[65478,267178,1093138,4481502]);
   assert.equal(extraProfiles.reduce((n,p)=>n+p.examples,profiles.examples),5928784);
 }
 const sixRowCount=await page.evaluate(()=>{
   const seen=new Set();
   let prev=-1n;
   for(const q of prefList){
    if(q<=prev||weight(q)>2||q>=2n**97n)throw Error('bad sparse prefix');
    prev=q;
    const w=fixedSix(q),result=evalFamily(w);
    if(!result.unit||result.db!==-1n||w[0]!==8n*q+7n||bits(w[0]).length>100)throw Error('bad six');
    seen.add(w.map(String).sort().join(','));
   }
   if(seen.size!==4754)throw Error('bad count');
   for(let len=6;len<=100;len++){
     $('cap').value=len;
     $('cap').dispatchEvent(new Event('input'));
     const k=len-3,target=1+k+k*(k-1)/2;
     if(+$('qRank').max!==target||prefList.filter(x=>bits(x).length<=k).length!==target)throw Error('cutoff');
   }
   return seen.size;
 });
 await page.click('#qEmpty');
 assert.match(await page.locator('#qStatus').innerText(),/q = 0，首词为 7/);
 await page.click('#qPrev');
 assert.equal(await page.locator('#qRank').inputValue(),'4754');
 await page.click('#qNext');
 assert.equal(await page.locator('#qRank').inputValue(),'1');
 await page.click('[data-bit="1"]');await page.click('[data-bit="5"]');
 assert.match(await page.locator('#qStatus').innerText(),/q = 34，首词为 279/);
 await page.click('[data-bit="2"]');
 assert.match(await page.locator('#qStatus').innerText(),/已经选了两位/);
 await page.click('[data-bit="5"]');await page.click('[data-bit="2"]');
 assert.match(await page.locator('#qStatus').innerText(),/q = 6，首词为 55/);
 for(const q of [12,24,48]){
  await page.click('[data-q="'+q+'"]');
  assert((await page.locator('#qStatus').innerText()).includes('首词为 '+(8*q+7)));
 }
 await page.click('#qEdit');assert.match(await page.locator('#show').innerText(),/6 行/);
 await page.click('#maxBits');
 await page.click('#qDisplay summary');
 assert.equal(await page.locator('#qRank').inputValue(),'4754');
 assert.equal(await page.locator('#qSlots button[aria-pressed="true"]').count(),2);
 const sixEnd=await page.locator('#qDisplay').innerText();
 assert.match(sixEnd,/det = -1/);
 const rayCounts=await page.evaluate(()=>window.statusCounts.filter(row=>row.finite));
 assert.equal(rayCounts.length,extraProfiles?12:8);
 for(const row of rayCounts){
   const [n,C,f,_,i,o]=packing[row.m-1];
   assert.deepEqual([n,C,f,i,o],[row.m,row.parameters.reduce((a,b)=>a+b,0),row.finite,row.infinite,row.open]);
   assert.equal(row.parameters[0],f+o);
 }
 if(extraProfiles)assert.deepEqual(rayCounts.at(-1).parameters,[14842,166136,26740,293,1]);
 for(const [i,state,score] of [[0,'finite',0],[1,'infinite',1],[3,'open',0],[4,'finite',0],[2,'infinite',4]]){
   await page.locator('[data-ray]').nth(i).click();
   assert.equal(await page.locator('#extent').getAttribute('data-result'),state);
   assert.equal(await page.isVisible('#raySpace'),score>0);
   assert.equal(await page.locator('#rayControls input').count(),score);
   if(score){
     const result=await page.evaluate(()=>{
       const seen=new Set();
       for(let k=0;k<=35;k++){
         for(const field of $('rayControls').querySelectorAll('input')){
           field.value=k;field.dispatchEvent(new Event('input'));
         }
         if(!evalFamily(activeRay).unit||activeRay.map(weight).sort((a,b)=>a-b).join()!=prof.b.join())throw Error('interactive parameter');
         seen.add(activeRay.map(String).sort().join());
       }
       return seen.size;
     });
     assert.equal(result,36);
   }
 }
 await page.click('#rayEdit');
 assert.match(await page.locator('#show').innerText(),/12 行/);
 await page.click('#rayDisplay summary');
 const widths=[1440,1024,820,760,560,390,350,320];
 for(let w of widths){
  await page.setViewportSize({width:w,height:w<=560?850:960});
  assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),w);
 }
 await page.click('#qDisplay summary');
 await page.evaluate(()=>{$('cap').value=6;$('cap').dispatchEvent(new Event('input'))});
 assert.equal(await page.locator('#qRank').inputValue(),'1');
 assert.equal(await page.locator('#qRank').getAttribute('max'),'7');
 await page.click('[data-q="48"]');
 assert.equal(await page.locator('#cap').inputValue(),'9');
 await page.setViewportSize({width:1340,height:930});
 await page.click('[data-size="3"]');
 assert.equal(await page.locator('.entry').count(),16);
 await page.check('#same');assert.equal(await page.locator('.entry').count(),7);
 await page.fill('#find','136');assert.equal(await page.locator('.entry').count(),1);
 await page.click('#next');assert.match(await page.locator('#show').innerText(),/136/);
 await page.fill('#find','99999999'); assert.equal(await page.locator('.entry').count(),0);
 await page.click('[data-size="4"]');
 assert.equal(await page.locator('.entry').count(),130);
 await page.click('#prev');assert.match(await page.locator('#show').innerText(),/130 组/);
 await page.click('#use');await page.click('#zero');assert.match(await page.locator('#show').innerText(),/行列式为零/);
 await page.selectOption('#base','2');await page.fill('#input','1001,1100,10001000');await page.click('#check .primary');assert.match(await page.locator('#show').innerText(),/G = 24/);
 await page.fill('#input','01,1');await page.click('#check .primary');assert.notEqual(await page.locator('#error').innerText(),'');
 await page.fill('#input','ε,11');await page.click('#check .primary');assert.match(await page.locator('#show').innerText(),/权重超出范围/);
 await page.fill('#input','ε');await page.click('#check .primary');assert.match(await page.locator('#show').innerText(),/G = 1/);
 await page.selectOption('#mode','10');assert(await page.isVisible('#second'));
 await page.click('#genEdit');assert.match(await page.locator('#show').innerText(),/10 行/);
 await page.setViewportSize({width:360,height:820});
 await page.click('#show summary');assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),360);
 for(const dest of await page.locator('a').evaluateAll(links=>links.map(link=>link.getAttribute('href')))){
    assert(dest);
    if(dest.startsWith('#'))assert.equal(await page.locator(dest).count(),1);
    else assert(fs.statSync(path.join(root,dest)).isFile());
 }
 await page.fill('#input', '1'.repeat(128));
 await page.selectOption('#base','2');
 await page.click('#check .primary');
 assert.match(await page.locator('#show').innerText(),/权重超出范围/);
 assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),360);
 await page.fill('#input', '1'.repeat(129));
 await page.click('#check .primary');
 assert.match(await page.locator('#error').innerText(),/128/);
 assert.deepEqual(errors,[]);assert.deepEqual(requests,[]);
 console.log(JSON.stringify({offline:true,browser:browser.version(),playwright:require('playwright/package.json').version,views:widths,verified:stats.length,parameters:4*41,sixRowCount,sixRowCutoffs:95,profiles,extraProfiles,rayCounts,exactCounts,shortChecks,capChecks,errors,requests}));
}finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
