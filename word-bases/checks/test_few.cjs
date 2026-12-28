// This test uses a disposable, offline Chromium profile. The reader itself has no dependencies.
const fs = require('node:fs'), path = require('node:path');
const assert = require('node:assert/strict');
const {createHash} = require('node:crypto');
const {pathToFileURL} = require('node:url');
const {chromium} = require('playwright');
const root = path.resolve(__dirname, '..');
const csv = name => fs.readFileSync(path.join(root, 'evidence', name), 'utf8')
  .trim().split(/\r?\n/).slice(1).map(line=>line.split(','));

(async()=>{
  const errors=[], requests=[];
  const b=await chromium.launch({
    ...(process.env.BROWSER_BIN ? {executablePath:process.env.BROWSER_BIN} : {}),
    headless:true, args:['--disable-background-networking','--disable-component-update','--no-first-run']
  });
  try{
    const p=await b.newPage({offline:true,locale:'zh-CN',viewport:{width:1320,height:900}});
    p.on('pageerror',e=>errors.push(String(e)));
    p.on('console',m=>{if(m.type()==='error')errors.push(m.text())});
    p.on('request',r=>{if(!r.url().startsWith('file:'))requests.push(r.url())});
    await p.addInitScript(()=>{
      Object.defineProperty(navigator,'clipboard',{value:{writeText:async t=>{window.mockCopy=t}}});
    });
    await p.goto(pathToFileURL(path.join(root,'few.html')).href);
    const el=id=>p.locator('#'+id), get=id=>el(id).textContent(), click=id=>el(id).click();
    const preset=n=>el('presets').locator('button').nth(n).click();
    const input=async(c,m)=>{
      await el('profile').fill(c);
      await el('offset').fill(String(m));
      await click('apply');
    };
    const jump=async s=>{await el('ordinal').fill(s);await el('ordinal').press('Enter')};
    assert.equal(await get('number'),'恰有 3 组');
    const defaults=[
      ['23 27 127 191 223 239',[5,6]],
      ['15 27 127 191 223 247',[4,6]],
      ['15 23 127 191 223 251',[4,5]]
    ];
    for(const [j,[codes,holes]] of defaults.entries()){
      if(j)await click('next');
      assert.equal(await get('codes'),codes);
      assert.deepEqual((await p.locator('#lens .absent').allTextContents()).map(Number),holes);
      assert.ok(await el('lens').isVisible());
    }
    await preset(2);
    assert.ok(await el('lens').isHidden());
    assert.equal(await get('number'),'恰有 2 组');
    const first='7 47 127 191 223 511 767', second='7 31 127 191 239 511 767';
    assert.equal(await get('codes'), first);
    await click('next');
    assert.equal(await get('codes'), second);
    assert.equal(await p.locator('#words tr.highlight').count(),2);
    await click('copy');
    assert.equal(await p.evaluate(()=>window.mockCopy),second);
    await click('plus');
    assert.equal(await el('ordinal').inputValue(),'2');
    assert.equal(await get('codes'),second.split(' ').map(x=>2*Number(x)+1).join(' '));
    await click('minus'); await click('prev');
    assert.equal(await get('codes'),first);
    await el('matViewBox').locator('summary').click();
    for(const [i,head] of ['Y^4','B3','T3'].entries()){
      await p.locator('[data-view="'+i+'"]').click();
      assert.equal(await p.locator('#matrix th').nth(1).textContent(),head);
      assert.equal(await p.locator('#matrix td').count(),56);
      assert.equal(await p.evaluate(i=>Array.from(document.querySelectorAll('#matrix tbody tr')).every((row,r)=>
        Array.from(row.cells).every((td,j)=>td.textContent===String(j?result.matrices[i][r][j-1]:result.codes[r]))),i),true);
    }
    await el('matViewBox').locator('summary').click();
    for(const [i,n] of [3,3,2,1,4,16,7,6,4,2].entries()){
      await preset(i);
      assert.equal(await get('number'),(i===8?'至少 ':'恰有 ')+n+' 组');
      assert.equal(await el('pager').isHidden(),n===1);
    }
    await preset(6);assert.ok((await get('kind')).includes('枚举'));
    await preset(5);
    await click('last');
    assert.equal(await el('ordinal').inputValue(),'16');
    assert.ok(await el('next').isDisabled());
    for(const invalid of ['17','0','-1','1.0','3a','9'.repeat(56)]){
      await jump(invalid);assert.ok(await el('jumpError').isVisible());
      assert.equal(await el('ordinal').inputValue(),'16');
    }
    await jump('07');
    assert.ok(await el('jumpError').isHidden());
    assert.equal(await el('ordinal').inputValue(),'7');
    const invalidInputs=[['',0],['1 0',0],['2 1 2',0],['0 2',0],['0 0',0],['-1',0],['x',0],['0',65],
      ['0',-1],['0',''],['0',1.5],[Array(33).fill(32).join(' '),0]];
    for(const [c,m] of invalidInputs){
      await input(c,m);assert.ok(await el('error').isVisible(),String([c,m]));
      assert.ok(await el('output').isHidden() && await el('result').isHidden());
    }
    await input('0',0);
    assert.equal(await get('codes'),'0');assert.ok((await get('words')).includes('ε'));
    assert.ok(await el('minus').isDisabled());
    await input('0 | 2，4 4、4｜6,6',3);
    assert.equal(await get('codes'),first);
    const allCounts=csv('three-counts.csv');
    assert.deepEqual(await p.evaluate(n=>Array.from({length:n},(_,i)=>
      [String(i+1),...profileCounts(i+1).map(String)]),allCounts.length),allCounts);
    const reference=csv('single-profiles.csv');
    const totals=[];
    for(const [a,profiles,complete,exactSets,sets,,digest] of csv('slots.log').slice(0,8)){
      const items=reference.filter(r=>r[0]===a).map(r=>[r[1].split(' ').map(Number),...r.slice(2).map(Number)]);
      const stats=await p.evaluate(items=>{
        const records=[];let full=0,known=0;
        for(const [c,initial,stable,last] of items){
          const q=plan(c), count=Number(q.count);
          if(q.exact){
            if(last!==0 || count!==initial || count!==stable)throw Error('wrong exact result '+c);
            full++;known+=count;
          }else if(count<4 || count>initial)throw Error('wrong lower bound '+c);
          for(let u=0n;u<q.count;u++){
            const d=compute(q,u,0);
            records.push(c.join(' ')+'|'+d.codes.join(' ')+'|'+d.signs.join(' '));
          }
        }
        return {full,known,records};
      },items);
      const r=stats.records;
      assert.equal(new Set(r).size,r.length);
      const h=createHash('sha256').update(r.sort().join('\n')+'\n').digest('hex');
      assert.deepEqual([items.length,stats.full,stats.known,r.length,h],
        [+profiles,+complete,+exactSets,+sets,digest]);
      totals.push({width:+a,profiles:+profiles,complete:+complete,completeSets:+exactSets,sets:+sets,sha256:h});
    }
    assert.deepEqual(['profiles','complete','completeSets','sets'].map(k=>totals.reduce((s,t)=>s+t[k],0)),
      [2055,659,3107,48337]);
    const short=csv('three-short.csv');
    const small=await p.evaluate(()=>{
      const out=[];
      for(const r of [4,5])for(const q of [1,2]){
        const c=Array(q).fill(2).concat(Array(r-q).fill(r-1));
        const x=plan(c);
        if(!x.exact || x.pieces[0].kind!=='short')throw Error('short piece');
        for(let u=0n;u<x.count;u++){
          const d=compute(x,u,0);
          out.push([String(r),String(q),d.tags.map(v=>v[1]).join(' '),d.codes.join(' '),...d.signs.map(String)]);
        }
      }
      return out;
    });
    assert.deepEqual(small,short);
    const endChecks=await p.evaluate(()=>{
      let done=0;
      for(let r=6;r<=32;r++)for(const q of [1,2]){
        const c=Array(q).fill(2).concat(Array(r-q).fill(r-1));
        const x=plan(c);
        if(!x.exact || x.count!==3n)throw Error('three-set piece');
        const seen=[];
        for(let u=0n;u<3n;u++){
          const d=compute(x,u,0), z=missingWitness(x.pieces[0],d.tags);
          const expected=z.light.map(t=>r-3+t);
          if(q===1)expected.push(r+1);
          if(expected.join()!==z.holes.join())throw Error('wrong omitted nodes');
          const alt=compute(x,u,64);
          if(!alt.codes.every((v,j)=>v===((d.codes[j]+1n)<<64n)-1n))throw Error('wrong lifting');
          seen.push(z.holes.join());done++;
        }
        if(new Set(seen).size!==3)throw Error('duplicate solutions');
      }
      return done;
    });
    assert.equal(endChecks,162);
    const sizes=[320,360,390,480,520,740,741,768,790,940,1024,1320,1440];
    const measure=async label=>{
      const bad=await p.evaluate(()=>[document.documentElement.scrollWidth>innerWidth?'document':'',
        ...Array.from(document.querySelectorAll('button')).filter(b=>b.offsetWidth&&b.scrollWidth>b.clientWidth+1)
          .map(b=>b.textContent)].filter(Boolean));
      assert.deepEqual(bad,[],label);
    };
    const huge=Array.from({length:32},(_,i)=>Math.min(31,i+8)).join(' '), count=9n**23n;
    for(const width of sizes){
      await p.setViewportSize({width,height:920});
      await preset(0);await measure('example '+width);
      await input('2 2 5 5 5 5 8 11 11 11 11 11',64);
      await click('last');assert.equal(await p.locator('.lensrow').count(),2);
      assert.equal(await el('ordinal').inputValue(),'9');
      await measure('two three-set pieces '+width);
      await input(huge,64);await click('last');
      assert.ok(await el('plus').isDisabled());
      assert.equal(await el('ordinal').inputValue(),String(count));
      assert.equal(await p.locator('#words tr').count(),32);
      assert.ok((await get('number')).startsWith('至少 '));
      await measure('large input '+width);
    }
    await jump(String(count-2n));
    assert.equal(await el('ordinal').inputValue(),String(count-2n));
    await click('next');
    assert.equal(await el('ordinal').inputValue(),String(count-1n));
    assert.deepEqual(errors,[]);assert.deepEqual(requests,[]);
    console.log(JSON.stringify({version:b.version(),offline:true,countsThrough:allCounts.length,totals,
      invalidInputs:invalidInputs.length,endChecks,shortLists:small.length,largeCount:String(count),sizes,errors,requests},null,2));
  }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
