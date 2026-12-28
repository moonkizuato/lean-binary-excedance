// Run with Node and Playwright. The reader works without either.
const fs=require('node:fs'),path=require('node:path');
const {chromium}=require('playwright');
const {pathToFileURL}=require('node:url');
const assert=require('node:assert/strict');
const root=path.resolve(__dirname,'..');
const read=name=>fs.readFileSync(path.join(root,'evidence',name),'utf8').trim();
const csv=name=>read(name).split(/\r?\n/).slice(1).map(row=>row.split(','));

(async()=>{
  const b=await chromium.launch({
    ...(process.env.BROWSER_BIN?{executablePath:process.env.BROWSER_BIN}:{}),
    headless:true,args:['--disable-background-networking','--disable-component-update','--no-first-run']
  });
  const errors=[],requests=[];
  try{
    const page=await b.newPage({locale:'zh-CN',offline:true,viewport:{width:1380,height:1000}});
    page.on('pageerror',e=>errors.push(String(e)));
    page.on('console',m=>{if(m.type()==='error')errors.push(m.text())});
    page.on('request',r=>{if(!r.url().startsWith('file:'))requests.push(r.url())});
    await page.addInitScript(()=>{Object.defineProperty(navigator,'clipboard',{value:{writeText:async v=>{window.mockCopy=v}}})});
    await page.goto(pathToFileURL(path.join(root,'fixed.html')).href);
    const el=id=>page.locator('#'+id),text=id=>el(id).textContent(),click=id=>el(id).click();
    const sample=i=>el('samples').locator('button').nth(i).click();
    const select=i=>el('choices').locator('button').nth(i).click();
    const go=async(c,m)=>{
      await el('profile').fill(c);
      await el('offset').fill(String(m));
      await el('offset').press('Enter');
    };
    const setN=async n=>{await el('width').fill(String(n));await el('width').press('Enter')};
    const codes=()=>page.locator('#wordRows td:last-child').allTextContents();
    const fit=async()=>assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1));
    assert.equal(new URL(page.url()).protocol,'file:');
    assert.deepEqual(JSON.parse(await text('tableData')),JSON.parse(read('fixed-pieces.json')));
    assert.deepEqual(JSON.parse(await text('seriesData')),JSON.parse(read('fixed-series.json')));
    assert.equal(await text('current'),'9');
    assert.equal(await text('det'),'det B = 1');
    const extra='5 31 47 62 255 383 447 507';
    assert.equal((await codes()).join(' '),extra);
    assert.equal(await page.locator('#wordRows .new').count(),1);
    await click('copy');
    assert.equal(await page.evaluate(()=>window.mockCopy),extra);
    await page.locator('#raw summary').click();
    assert.equal(await page.locator('#matrix td').count(),64);
    await click('minus');
    assert.equal(await text('current'),'8');
    assert(await el('choices').locator('button').last().isDisabled());
    const zero=[];
    for(let i=0;i<8;i++){
      await select(i);
      zero.push(await codes());
    }
    assert.equal(new Set(zero.map(a=>a.join(' '))).size,8);
    await click('plus');
    assert.equal((await codes()).join(' '),extra);
    for(let i=0;i<8;i++){
      await select(i);
      assert.deepEqual(await codes(),zero[i].map(v=>String(2n*BigInt(v)+1n)));
    }
    await select(8);
    await click('plus');
    assert.deepEqual(await codes(),extra.split(' ').map(v=>String(2n*BigInt(v)+1n)));
    await click('changeOffset');
    assert.equal(await text('current'),'8');
    await click('changeOffset');
    assert.equal((await codes()).join(' '),extra);
    for(const [i,k] of [[1,9],[2,6],[3,7]]){
      await sample(i);
      assert.equal(await text('current'),String(k));
      for(let j=0;j<k;j++){
        await select(j);
        assert.match(await text('det'),/^det B = -?1$/);
      }
    }
    await sample(4);
    assert(await el('beyond').isVisible() && await el('result').isHidden());
    await go('0，1、2,3',0);
    assert.equal(await text('current'),'1');
    assert.equal((await codes()).join(' '),'0 1 3 7');
    await go('0',0);
    assert.equal(await text('det'),'det B = 1');
    assert.match(await text('wordRows'),/ε/);
    for(const [v,m] of [['',0],['1 2 1',0],['0 0',0],['1.5 2 2',1],['1,1,',0],['1 1',-1],['0',257],['0','1e2'],[Array(193).fill(192).join(' '),0]]){
      await go(v,m);
      assert(await el('error').isVisible() && await el('result').isHidden() && await el('beyond').isHidden());
    }
    await go(Array(192).fill(191).join(' '),256);
    assert(await el('plus').isDisabled());
    assert.equal(await page.locator('#wordRows tr').count(),192);
    assert(await el('raw').isHidden());
    await fit();
    const profileAudit=await page.evaluate(rows=>{
      let small=0,changes=0,tests=0;
      for(const [n,c,z,v] of rows){
        const weights=parse(c), a=labelSets(weights,0), b=labelSets(weights,1);
        if(Number(n)!==weights.length)throw Error('length');
        if(+z>8){if(!a.reason||!b.reason)throw Error('failed cutoff '+c);continue}
        if(a.bases.length!==+z || b.bases.length!==+v || a.adds!==(z!==v))throw Error('size '+c);
        small++;changes+=Number(v)-Number(z);
        for(const {bases,m} of [a,b]){
          for(const labels of bases){
            const matrix=weights.map((h,j)=>rowB(spelling(h+m,labels[j]),weights.length,m));
            const d=determinant(matrix);
            if(d*d!==1n)throw Error('nonunit '+c);
            tests++;
          }
        }
      }
      return {profiles:rows.length,small,changes,tests};
    },csv('single-profiles.csv'));
    assert.equal(profileAudit.profiles,2055);
    assert.equal(profileAudit.changes,1);
    await click('byCount');
    const countAudit=await page.evaluate(rows=>{
      for(const [n,all,...v] of rows){
        for(let i=0;i<8;i++){
          const f=series[i],z=coef(+n,f.zero),p=coef(+n,f.positive);
          if(z!==BigInt(v[i])||p!==BigInt(v[i===7?8:i]))throw Error('series discrepancy '+n);
        }
      }
      return rows.length;
    },csv('fixed-counts.csv'));
    assert.equal(countAudit,129);
    for(let k=1;k<=8;k++){
      await el('countRows').locator('button').nth(k-1).click();
      assert.match(await text('choiceK'),new RegExp(`恰好 ${k} 组`));
      assert.equal(await el('plot').locator('svg').count(),1);
    }
    assert.match(await text('growth'),/128 张表/);
    await setN(15);
    assert.match(await text('boundary'),/尚未/);
    await setN(0);
    assert.deepEqual((await page.locator('#countRows tr:first-child td').allTextContents()).slice(1),['1','1']);
    await setN(10000);
    assert((await page.locator('#countRows tr:last-child td:last-child').textContent()).length>3000);
    await fit();
    for(const n of ['','3.1','-1','10001']){
      await setN(n);
      assert(await el('badN').isVisible() && await el('summary').isHidden());
    }
    const widths=[1380,768,393,320];
    for(const w of widths){
      await page.setViewportSize({width:w,height:900});
      await setN(10000);
      await fit();
      await setN(16);
      await fit();
      await click('byProof');
      await fit();
      await click('byList');
      await fit();
      await sample(0);
      await fit();
      await click('byCount');
    }
    assert.deepEqual(requests,[]);
    assert.deepEqual(errors,[]);
    console.log(JSON.stringify({profileAudit,countAudit,offsets:[0,1,2,256],widths,
      links:'file',example:extra,errors,requests},null,2));
  }finally{
    await b.close();
  }
})().catch(e=>{console.error(e);process.exitCode=1});
