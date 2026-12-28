// The document works offline. This test additionally uses Node and Playwright.
"use strict";
const {chromium}=require("playwright");
const {pathToFileURL,fileURLToPath}=require("node:url");
const path=require("node:path"),fs=require("node:fs"),assert=require("node:assert/strict");
const root=path.resolve(__dirname,"..");

(async()=>{
 const b=await chromium.launch({
   ...(process.env.BROWSER_BIN?{executablePath:process.env.BROWSER_BIN}:{}),
   headless:true,args:["--disable-background-networking","--disable-component-update","--no-first-run"]
 });
 const errors=[],requests=[];
 try{
   const p=await b.newPage({locale:"zh-CN",offline:true,viewport:{width:1390,height:1100}});
   p.on("pageerror",e=>errors.push(e.message));
   p.on("console",m=>{if(m.type()==="error")errors.push(m.text())});
   p.on("request",r=>{if(!r.url().startsWith("file:"))requests.push(r.url())});
   await p.goto(pathToFileURL(path.join(root,"path.html")).href);
   const protocol=new URL(p.url()).protocol;
   assert.equal(protocol,"file:");
   const links=await p.locator("a").evaluateAll(es=>[...new Set(es.map(e=>e.href))]);
   for(const u of links){
      assert.equal(new URL(u).protocol,"file:");
      assert(fs.statSync(fileURLToPath(u)).isFile());
   }
   const click=id=>p.locator("#"+id).click(),text=id=>p.locator("#"+id).textContent();
   const fill=async obj=>{for(const [id,value] of Object.entries(obj))await p.locator("#"+id).fill(String(value))};
   const sample=(prefix,i)=>p.locator("#"+prefix+"Samples button").nth(i).click();
   const result=async(id,value)=>assert.equal(await text(id),String(value),id);
   const fit=async()=>assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1));
   await result("actualDet",2);await result("absDet",2);await result("gapIndex",2);
   assert.deepEqual(await p.locator("#arrows .arrow").allTextContents(),["1 → 3","3 → 4","7 → 6"]);
   await click("useArrows");
   await fill({magA:1});await click("runInverse");await result("absDet",1);
   await fill({magA:2});await click("runInverse");await result("absDet",2);
   assert.equal(await p.locator("#light").inputValue(),"2 4 5 6 8");
   await fill({domain:"1 2",image:"1 5"});await click("runInverse");
   assert.match(await text("inverseErr"),/收缩/);
   await fill({chainM:0,magA:1,domain:"",image:""});await click("runInverse");
   await result("actualDet",1);assert.match(await text("arrows"),/空映射/);
   await sample("path",1);await result("actualDet",0);
   await sample("path",2);await result("actualDet",1);await result("firstM",1);await result("unitCount",65);
   assert.match(await text("pathWords"),/111110/);
   await sample("path",3);await result("absDet",4);
   await fill({light:"1 1"});await click("runPath");assert.match(await text("pathErr"),/严格递增/);
   await fill({light:"<a>",heavy:"1"});await click("runPath");assert.match(await text("pathErr"),/整数/);
   await fill({light:"3，1、2",heavy:"4,5,6",offset:24});await click("runPath");await result("absDet",4);
   await click("tabEdge");await result("edgeCount",8);await result("edgeBase",4);
   await sample("edge",1);await result("edgeCount",4);
   await sample("edge",2);assert(BigInt(await text("edgeDetTop"))**2n>=4n);
   await p.locator("#edgeChips button").last().click();assert.equal(BigInt(await text("edgeDetTop"))**2n,1n);
   await fill({height:5});await click("runEdge");assert.match(await text("edgeErr"),/高度/);
   await click("tabPoly");await result("possible","无解");await result("gridIndex",5);await result("minDegree",6);
   await fill({values:"5 0 0 0 0"});await click("runPoly");await result("possible","有解");await result("gridIndex",5);
   await sample("poly",1);await result("minDegree",3);
   await sample("poly",2);await result("minDegree",3);
   assert.deepEqual(await p.locator("#coeff .slot").allTextContents(),["c0 = 0","c1 = 1","c2 = 1","c3 = -1"]);
   await sample("poly",3);await result("minDegree",5);
   await fill({nodes:"0 0",values:"1 2"});await click("runPoly");assert.match(await text("polyErr"),/重复/);
   await fill({nodes:"0 30"});await click("runPoly");assert.match(await text("polyErr"),/24/);
   await fill({nodes:"3 2 1",values:"9 9 9",degree:0});await click("runPoly");
   await result("gridIndex","∞");await result("possible","有解");await result("minDegree",2);
   await fill({values:"9 9 8"});await click("runPoly");await result("possible","无解");
   const widths=[1390,920,760,390,320];
   for(const width of widths){
     await p.setViewportSize({width,height:940});
     await click("tabPath");
     for(let i=0;i<4;i++){await sample("path",i);await fit()}
     await fill({light:"",heavy:Array.from({length:18},(_,i)=>i+25).join(" "),offset:24});
     await click("runPath");await result("pathErr","");await fit();
     await p.locator("#pathResult details summary").first().click();await fit();
     await click("tabEdge");for(let i=0;i<3;i++){await sample("edge",i);await fit()}
     await click("tabPoly");for(let i=0;i<4;i++){await sample("poly",i);await fit()}
     await fill({nodes:"-999999999999999990 -999999999999999966",values:"0 999999999999999999999999999999",degree:24});
     await click("runPoly");await result("possible","有解");await fit();
   }
   const rows=fs.readFileSync(path.join(root,"evidence","path-histogram.csv"),"utf8").trim().split(/\r?\n/).slice(1);
   const totals=await p.evaluate(records=>{
     function subsets(list,k){
       if(k===0)return [[]];
       if(!list.length||k>list.length)return [];
       return subsets(list.slice(1),k-1).map(x=>[list[0],...x]).concat(subsets(list.slice(1),k));
     }
     const hist=new Map();
     let sets=0,maps=0,edge=0,grids=0,indices=0,randomCases=0,longest=0;
     for(let n=1;n<=9;n++)for(let k=0;k<n;k++){
       const q=n-1-k;
       for(const E of subsets(upto(n-1),q))for(const Y of subsets(upto(n),k+1)){
         const v=adjacent(E,Y);
         const key=[n,q,k+1,v.a,v.a?v.r:""].join(",");
         hist.set(key,(hist.get(key)||0)+1);
         sets++;
       }
     }
     for(const line of records){
       const cells=line.split(","),n=+cells[0],q=+cells[1],k=+cells[2]-1,a=+cells[3],r=+cells[4],v=+cells[5];
       const key=cells.slice(0,5).join(",");
       if(n<=9){
         need((hist.get(key)||0)===v,"Python 对照表不一致 "+key);
         hist.delete(key);
       }
       need(q===n-k-1,"参数异常");
       const amount=a?C(n-a+k-Number(r>0),2*k):counts(n,k).hist[0];
       need(amount===BigInt(v),"分布不一致");
     }
     need(hist.size===0,"表中缺行");
     for(let M=0;M<=8;M++)for(let k=0;k<=M;k++){
       const lists=subsets(upto(M),k),mark=Array(k+1).fill(0);
       for(const d of lists)for(const e of lists){
          if(e.some((v,i)=>i>0&&v-e[i-1]>d[i]-d[i-1]))continue;
          const a=2,rev=inversePair(M,a,d,e),out=adjacent(rev.E,rev.Y);
          need(out.a===a&&same(out.d,d)&&same(out.e,e),"映射不一致");
          mark[rev.r]++;maps++;
       }
       mark.forEach((v,r)=>need(BigInt(v)===C(M+k-Number(r>0),2*k),"方向统计不一致"));
     }
     for(let n=2;n<=9;n++)for(let h=0;h<n-1;h++)for(let m=0;m<=3;m++)
       for(let u=1;u<=n;u++)for(let w=1;w<=h+m+1;w++){edgeCase(n,h,m,w,u);edge++}
     // Compute indices independently from the minors of the original evaluation matrix.
     function gcd(x,y){while(y)[x,y]=[y,x%y];return x}
     for(let M=0;M<=9;M++)for(let mask=0;mask<2**Math.max(0,M-1);mask++){
       const X=range(M+1).filter(i=>i===0||i===M||(mask>>(i-1)&1));
       const Y=X.map(x=>BigInt(x)-7n);
       let dmin=M;
       for(let D=X.length-1;D<=M;D++){
         const z=repairGrid(Y,X.map(x=>BigInt(x*x-1)),D,false);
         let idx=0n;
         for(const J of subsets(range(D+1),X.length)){
           const a=X.map(x=>J.map(j=>C(x,j)));
           idx=gcd(idx,magnitude(det(a)));
         }
         need(idx===z.index,"插值指数不一致");
         if(idx===1n)dmin=Math.min(dmin,D);
         indices++;
       }
       const ids=repairGrid(Y,X.map(x=>BigInt(x)),M);
       need(ids.min===dmin,"最低次数不一致");
       grids++;
     }
     let seed=7;
     for(let M=0;M<=24;M++){
       const count=M<10?2**Math.max(M-1,0):120;
       for(let j=0;j<count;j++){
         seed=(seed*16807)%2147483647;
         const X=range(M+1).filter(t=>t===0||t===M||((M<10?j:seed)>>(t-1)&1)).map(BigInt);
         for(let D=0;D<=M;D++){
           const v=repairGrid(X,X.map((t,i)=>t+BigInt(i**3)),D,false);
           if(!v.fail)for(const c of v.coeff)longest=Math.max(longest,String(c).length);
           randomCases++;
         }
       }
     }
     return {sets,maps,edge,grids,indices,randomCases,longest,ledgerRows:records.length};
   },rows);
   assert.equal(totals.grids,512);assert.equal(totals.indices,2305);assert.equal(totals.randomCases,37009);
   assert.deepEqual(errors,[]);assert.deepEqual(requests,[]);
   console.log(JSON.stringify({protocol,widths,...totals,links:links.length,errors,requests},null,2));
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
