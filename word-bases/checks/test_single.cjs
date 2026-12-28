// Playwright is a test dependency only. The distributed page is standalone.
const fs = require('node:fs'), path = require('node:path');
const assert = require('node:assert/strict');
const {pathToFileURL} = require('node:url');
const {chromium} = require('playwright');
const root = path.resolve(__dirname, '..');
const file = path.join(root,'single.html');
const csv = f => fs.readFileSync(path.join(root,'evidence',f),'utf8').trim().split(/\r?\n/).slice(1);

(async()=>{
  const errors=[], requests=[];
  const browser=await chromium.launch({
    ...(process.env.BROWSER_BIN ? {executablePath:process.env.BROWSER_BIN} : {}), headless:true,
    args:['--disable-background-networking','--disable-component-update','--no-first-run']
  });
  try{
    const p=await browser.newPage({offline:true,locale:'zh-CN',viewport:{width:1320,height:950}});
    p.on('pageerror',e=>errors.push(String(e)));
    p.on('console',m=>{if(m.type()==='error')errors.push(m.text())});
    p.on('request',r=>{if(!r.url().startsWith('file:'))requests.push(r.url())});
    await p.goto(pathToFileURL(file).href);
    assert.equal(await p.locator('#codeLine').textContent(),'1919 4094 7935 8063 15359 16255 28671 31743');
    const saved=Buffer.from(await p.locator('#embedded').textContent(),'base64');
    const lists=csv('single-lists.csv');
    let cursor=0;
    const signs=[...Array(9)].map(()=>[]);
    for(const row of lists){
      const [n,,ids,d]=row.split(',');
      signs[+n].push(+d);
      const key=ids.split(' ').map(Number);
      assert.equal(key.length,+n);
      for(const id of key)assert.equal(saved[cursor++],id);
    }
    assert.equal(cursor,saved.length);
    const totals=[];
    for(let w=1;w<=8;w++){
      const result=await p.evaluate(({w,signs})=>{
        const info=data(w);
        if(info.birth.length!==signs.length)throw Error('width total');
        let later=0;
        for(let t=0;t<signs.length;t++){
          const q=info.birth[t],a=calc(w,q,t);
          if(a.odet!==BigInt(signs[t])||a.bdet*a.bdet!==1n)throw Error('wrong determinant '+[w,q,t]);
          if(q>0){
            later++;
            if(!a.rows.some(r=>r.bits.endsWith('0')))throw Error('wrong offset');
          }
        }
        const chart=Array.from({length:info.stages.length},(_,i)=>info.stages[i]?.length||0);
        const profiles=[];
        for(const [key,idx] of info.profiles){
          const first=idx.filter(t=>info.birth[t]===0).length;
          const last=idx.reduce((h,t)=>Math.max(h,info.birth[t]),0);
          profiles.push([w,label(w,key),first,idx.length,last].join(','));
        }
        return {w,count:info.birth.length,later,chart,profiles};
      },{w,signs:signs[w]});
      const expected=csv('single-profiles.csv').filter(row=>row.startsWith(w+','));
      assert.deepEqual(result.profiles.sort(),expected.sort());
      assert.equal(result.chart.join(' '),csv('single-counts.csv')[w-1].split(',').at(-1));
      result.profiles=result.profiles.length;
      totals.push(result);
    }
    const click=q=>p.locator(q).click();
    const value=q=>p.locator(q).textContent();
    await click('button[data-width="5"]');
    assert.equal(await value('#codeLine'),'11 13 23 31 62');
    await click('#useProfile');
    await click('#all');
    assert.match(await value('#summary'),/17 组/);
    await click('#last');
    assert.equal(await value('#codeLine'),'11 13 23 31 62');
    await click('#previous');
    assert.equal(await p.locator('#rank').inputValue(),'16');
    await click('#next');
    assert.equal(await p.locator('#rank').inputValue(),'17');
    await click('#clear');
    assert.match(await value('#summary'),/306 组/);
    await p.locator('#profile').fill('4 3 2 4 2');
    await p.locator('#profile').press('Enter');
    assert.equal(await p.locator('#profile').inputValue(),'2 2 3 4 4');
    await p.locator('#profile').fill('0 0 0 0 0');
    await p.locator('#profile').press('Enter');
    assert.match(await value('#message'),/不可行/);
    await p.locator('#profile').fill('1 x');
    await p.locator('#profile').press('Enter');
    assert.match(await value('#message'),/请输入/);
    await click('button[data-width="6"]');
    assert.ok(await p.locator('#empty').isVisible());
    assert.ok(await p.locator('#result').isHidden());
    await click('#future');
    assert.equal(await value('#codeLine'),'62 95 111 247 383 447');
    await click('button[data-at="1"]');
    assert.match(await value('#summary'),/7 组/);
    await click('button[data-at="2"]');
    await click('#emptyAll');
    assert.match(await value('#summary'),/2,618 组/);
    await click('button[data-width="8"]');
    await click('#all');
    await p.locator('#rank').fill('290559');
    await p.locator('#rank').press('Enter');
    assert.equal(await value('#codeLine'),'1919 4094 7935 8063 15359 16255 28671 31743');
    await click('#inspect summary');
    assert.equal(await p.locator('#Bmatrix tbody tr').count(),8);
    for(let w=1;w<=8;w++){
      await click('#widths button:nth-child('+w+')');
      await p.locator('#at').fill('128');
      await p.locator('#at').press('Enter');
      if(w>1)await click('#last');
      const z=await p.evaluate(()=>[m,shown.every(r=>r.bits.endsWith('1')),$('status').textContent]);
      assert.equal(z[0],128);assert.ok(z[1]);assert.ok(z[2].includes('通过'));
    }
    const sizes=[];
    for(const w of [320,360,390,520,768,820,950,1024,1320,1440]){
      await p.setViewportSize({width:w,height:890});
      await click('button[data-width="8"]');
      const ok=await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth &&
        Array.from(document.querySelectorAll('button:not([hidden])')).every(b=>!b.offsetWidth||b.scrollWidth<=b.clientWidth+1));
      assert.ok(ok,'overflow at '+w);sizes.push(w)
    }
    assert.deepEqual(errors,[]);assert.deepEqual(requests,[]);
    console.log(JSON.stringify({version:browser.version(),offline:true,records:lists.length,
      bytes:saved.length,totals,sizes,errors,requests},null,2));
  }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
