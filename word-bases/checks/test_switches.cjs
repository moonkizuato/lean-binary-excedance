// Independent composition recursion and exact checks for the offline reader.
'use strict';
const {chromium}=require('playwright');
const {pathToFileURL,fileURLToPath}=require('node:url');
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const root=path.resolve(__dirname,'..');
const table=fs.readFileSync(path.join(root,'evidence/support-switches.csv'),'utf8').trim().replaceAll('\r','');

// Encode each digit into a base-17 word. No sum at n <= 8 can carry.
// Enumerate the first tile recursively. The Python census uses break masks.
function census(n){
 const rows=[],hist=new Map();
 function rec(i,key,degree){
  if(i===n){rows.push([key,degree]);return}
  for(let end=i+1;end<=n;end++)for(let p=i;p<end;p++)rec(end,key+(end-i)*17**p,degree+1);
 }
 rec(0,0,0);
 for(const [x,h] of rows)for(const [y,t] of rows){
  const v=x+y;
  let r=hist.get(v);
  if(!r){r=new Uint32Array(2*n-1);hist.set(v,r)}
  r[h+t-2]++;
 }
 return [rows.length**2,hist];
}
function reference(){
 let vectors=0,pairs=0,csvRows=0;
 const ref={};
 for(let n=2;n<=8;n++){
  const [count,hist]=census(n);
  vectors+=hist.size;pairs+=count;
  const distinct=new Set();
  const phases=table.split('\n').slice(1).map(x=>x.split(',')).filter(x=>+x[0]===n);
  ref[n]=[];
  for(const [,i,k,vs,cs,a,b] of phases){
   const expected=new Set(vs.split('|').map(v=>v.split(' ').reduce((s,e,j)=>s+Number(e)*17**j,0)));
   for(const [key,h] of hist){
    distinct.add(h.join(' '));
    if(h.join(' ')===cs)assert(expected.delete(key),'unlisted winner '+key);
   }
   assert.equal(expected.size,0);
   ref[n].push([+i,+k,a,b]);csvRows++;
  }
  const at=(z,b)=>{
   const val=p=>p.split(' ').reduce((v,c,j)=>v+BigInt(c)*z**BigInt(j)*b**BigInt(2*n-2-j),0n);
   let v=-1n,win;
   for(const p of distinct){
    const x=val(p);
    if(x>v){v=x;win=p}
    else if(x===v)win=null;
   }
   return win;
  };
  for(const [,i,, ,p,a,b] of phases){
   if(a){
    assert.equal(at(BigInt(a),10n**12n),p);
    assert.equal(at(BigInt(b),10n**12n),phases[+i][4]);
   }
  }
 }
 return {pairs,vectors,csvRows,ref};
}
(async()=>{
 const {pairs,vectors,csvRows,ref}=reference();
 assert.deepEqual([pairs,vectors,csvRows],[1140573,145077,17]);
 const browser=await chromium.launch({
  ...(process.env.BROWSER_BIN?{executablePath:process.env.BROWSER_BIN}:{}),
  headless:true,args:['--disable-background-networking','--disable-component-update','--no-first-run']
 });
 const errors=[],requests=[];
 try{
  const p=await browser.newPage({locale:'zh-CN',offline:true,viewport:{width:1360,height:980}});
  p.setDefaultTimeout(15000);
  p.on('pageerror',e=>errors.push(e.message));
  p.on('console',m=>{if(m.type()==='error')errors.push(m.text())});
  p.on('request',r=>{if(!r.url().startsWith('file:'))requests.push(r.url())});
  await p.goto(pathToFileURL(path.join(root,'switches.html')).href);
  const protocol=new URL(p.url()).protocol;
  assert.equal(protocol,'file:');
  assert.equal(await p.evaluate(()=>CSV),table);
  const links=await p.locator('a').evaluateAll(nodes=>nodes.map(a=>a.href));
  const by=id=>p.locator('#'+id),read=id=>by(id).textContent(),click=id=>by(id).click();
  const enter=async(id,v)=>{await by(id).fill(v);await by(id).press('Enter')};
  assert.equal(await read('support'),'4');
  assert.equal(await read('vectors'),'20600602');
  assert.equal(await read('bound'),'522327469384772829789152505');
  await enter('z','-1');
  assert.match(await read('zError'),/保留/);
  assert.equal(await read('vectors'),'20600602');
  await enter('z','1/0');
  assert.match(await read('zError'),/分母/);
  await enter('z','0');
  assert.match(await read('zError'),/大于零/);
  await enter('z','7/10');
  await p.locator('#lengths button').nth(3).click();
  assert.equal(await read('ties'),'2 种并列');
  assert.equal(await read('vectors'),'2230330322');
  await p.locator('#cuts button').first().click();
  assert.equal(await read('support'),'2');
  await p.locator('#cuts button').nth(1).click();
  assert.equal(await read('support'),'4');
  await click('long');
  assert.equal(await read('limSupport'),'3 或 4');
  await enter('x','26');
  assert.match(await read('xError'),/25/);
  await enter('x','.1');
  assert.equal(await read('limSupport'),'2');
  for(let i=0;i<8;i++){
   await p.locator('#jumps button').nth(i).click();
   assert.equal(await read('limSupport'),(i+2)+' 或 '+(i+3));
  }
  const proof=await p.evaluate(ref=>{
   function check(v,msg){if(!v)throw Error(msg)}
   let weights=0,edges=0,samples=0,guarantees=0;
   for(const n in ref){
    for(let m=1;m<=1200;m++){
     const z=BigInt(m)*10n**9n;
     const r=ref[n].find(([i,k,a,b])=>!b||z<=BigInt(a));
     const w=phase(n,[BigInt(m),1000n]);
     check(w.length===1&&w[0].i===r[0]&&w[0].k===r[1],'diagram '+n+' '+m);
     weights++;
    }
    $('lengths').children[+n-2].click();
    for(const [i,k,a,b] of ref[n]){
     $('track').children[i-1].click();
     check($('support').textContent===String(k),'phase button');
     if(!a)continue;
     for(const [j,expected] of [[1,k],[2,ref[n][i][1]]]){
      $('cuts').children[i-1].children[j].click();
      check($('support').textContent===String(expected),'edge '+n+' '+i);
      edges++;
     }
    }
   }
   // Compare X to the junctions by cross-products, independently of heights.
   for(let m=0n;m<=2500n;++m){
    const q=m*m-400n*m-80000n;
    const expected=q<0n?[1]:[2];
    for(let r=2n;r<10n;r++){
     const f=m*r**r-100n*(r+1n)**(r+1n);
     if(f>0n)expected.splice(0,expected.length,Number(r+1n));
     if(f===0n)expected.push(Number(r+1n));
    }
    check(String(leading([m,100n]).active)===String(expected),'limit '+m);
    samples++;
   }
   // Check all four tests and every possible integer competitor at both
   // endpoints. The first integer passing the tests also has a failing predecessor.
   for(let r=2;r<=32;r++)for(const den of [10000n,10n**12n]){
    const {n,a,b}=cert(r,den),k=BigInt(r);
    const [f,g]=b,B=f/g+1n,E=4n**B,D=2n*(E*E+E+6n);
    for(const [[u,v],s,sign] of [[a,k,-1n],[b,k+1n,1n]]){
     check((u*k**k-v*(k+1n)**(k+1n))*den===sign*v*k**k,'target');
     const [l,h]=[u**s,(v*s)**s];
     check(l>h,'beats tail');
     const tests=[[l-h,h]];
     for(let j=1n;j<B;j++)if(j!==s){
      const [m,t]=j===1n?[2n*v+u,v]:[u**j,(v*j)**j];
      tests.push([l*t-h*m,h*t]);
     }
     for(const [y,w] of tests)check(y>0n&&(n-1n)*g*y*y>f*(w*D)**2n,'margin');
    }
    function ok(m){
     if(m*f>B*(m-1n)*g||16n*E*E*f>(m-1n)*g||f*(E*D)**2n>=(m-1n)*g)return false;
     for(const [[u,v],s] of [[a,k],[b,k+1n]]){
      for(let j=0n;j<B;j++)if(j!==s){
       const [c,t]=j===0n?[1n,1n]:j===1n?[2n*v+u,v]:[u**j,(v*j)**j];
       const w=t*(v*s)**s,y=u**s*t-c*(v*s)**s;
       if((m-1n)*g*y*y<=f*(w*D)**2n)return false;
      }
     }
     return true;
    }
    check(ok(n)&&!ok(n-1n),'length');
    $('rank').value=String(r);$('radius').value=String(den);update();
    check($('bound').textContent===String(n),'rendered bound');
    guarantees++;
   }
   return {weights,edges,samples,guarantees};
  },ref);
  const sizes=[320,360,390,414,490,640,760,761,768,790,820,940,941,1024,1360,1680];
  for(const width of sizes){
   await p.setViewportSize({width,height:940});
   const result=await p.evaluate(()=>{
    const out=[];
    for(const k of [0,1,2,3,4,5]){
     mode(k>=3);
     if(k===0){len=8;applyZ('13/20')}
     if(k===1){len=7;applyZ('0.66')}
     if(k===2){len=2;applyZ('9'.repeat(32)+'/'+'8'.repeat(32))}
     if(k===3)showLimit('2+2√3');
     if(k===4)showLimit('27/4');
     if(k===5)showLimit('9'.repeat(32)+'/'+'8'.repeat(32));
     const wide=[...document.querySelectorAll('main,.card,.body,.view,aside,.fields,.pills,.modes,button,.cut,.bound,#bound,#bracket,.bar,.slab,.settings')].filter(e=>e.scrollWidth>e.clientWidth+1);
     if(document.documentElement.scrollWidth>innerWidth||wide.length)out.push([k,innerWidth,wide.map(e=>[e.className||e.id,e.scrollWidth,e.clientWidth])]);
    }
    return out;
   });
   assert.deepEqual(result,[],JSON.stringify(result).slice(0,500));
  }
  for(const href of links){
   const f=fileURLToPath(href);
   assert(f.startsWith(root+path.sep)&&fs.statSync(f).isFile(),href);
  }
  assert.deepEqual(requests,[]);assert.deepEqual(errors,[]);
  console.log(JSON.stringify({protocol,offline:true,links:links.length,pairs,vectors,csvRows,...proof,sizes,requests,errors},null,2));
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
