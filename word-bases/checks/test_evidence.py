"""Supplementary checks on the stored catalogues, memberships and failure paths."""
import json
import re
import sys
import unittest
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
import verify as v


class CrossChecks(unittest.TestCase):
    def test_html_and_source(self):
        text=(v.ROOT/'index.html').read_text(encoding='utf-8-sig')
        db=json.loads(text.split('const DB=',1)[1].split(', $=',1)[0])
        for k,file,section in [('3','Triples','catalogue'),('4','Four','examples4')]:
            self.assertEqual([tuple(w) for w in db[k]],v.literal(file,section))
        for ref in re.findall(r'href="([^"]+)"',text):
            if ref.startswith('#'):
                self.assertIn('id="'+ref[1:]+'"',text)
            else:
                self.assertTrue((v.ROOT/ref).is_file(),ref)
        self.assertNotIn('<script src=',text)
        self.assertNotIn('<link rel="stylesheet"',text)

    def test_excedance_counter(self):
        # Build full histograms from the raw definition at small orders.
        for n in range(1,8):
            histogram={}
            for p in permutations(range(n)):
                s=''.join('1' if a>i else '0' for i,a in enumerate(p[:-1]))
                histogram[s]=histogram.get(s,0)+1
            for u in range(1<<(n-1)):
                t=n-1-len(v.word(u))
                for y in range((1<<(t-1)) if t else 0,1<<t):
                    key=v.word(u)+''.join('1' if b=='0' else '0' for b in v.word(y)[::-1])
                    self.assertEqual(v.direct_count(u,y),histogram.get(key,0))

    def test_prefix_outside_unit_domain(self):
        for n in range(512):
            for width in (1,2,3,4):
                self.assertEqual(v.triangle(n,width),v.triangle(n,12)[:width])
                self.assertEqual(v.blocks(n,width),v.blocks(n,12)[:width])

    def test_negative_controls(self):
        # These edits are made on in-memory copies, never on evidence files.
        s=(v.ROOT/'evidence'/'reduced.txt').read_text(encoding='utf-8-sig')
        lines=s.strip().splitlines()
        with self.assertRaises(ValueError):
            v.parse('\n'.join(lines[1:]))
        with self.assertRaises(ValueError):
            v.parse(s.rstrip()+'\n'+lines[0])
        rows=v.parse(s)
        with TemporaryDirectory() as td:
            log=(v.ROOT/'evidence'/'lean-census.log').read_text(encoding='utf-8-sig')
            t=Path(td)/'modified.log'
            for codec in ("utf-8","utf-8-sig","utf-16"):
                t.write_text(log,encoding=codec)
                v.compare_lean(rows,t)
            t.write_bytes(b'')
            with self.assertRaises(ValueError):
                v.compare_lean(rows,t)
            t.write_text(log.replace('signed (1,','signed (-1,',1),encoding='utf-8')
            with self.assertRaises(ValueError):
                v.compare_lean(rows,t)
            t.write_text(log.replace('finiteCheck = true','finiteCheck = false'),encoding='utf-8')
            with self.assertRaises(ValueError):
                v.compare_lean(rows,t)
            old=v.HERE
            try:
                cert=json.loads((v.HERE/'ladder.json').read_text(encoding='utf-8-sig'))
                cert[0][1]=[2]
                v.HERE=Path(td)
                (v.HERE/'ladder.json').write_text(json.dumps(cert),encoding='utf-8')
                with self.assertRaises(ValueError):
                    v.lift_all([])
            finally:
                v.HERE=old
        with self.assertRaises(ValueError):
            v.check_basis((1,1,3))
        with self.assertRaises(ValueError):
            v.check_basis((0,1,2))

    def test_paper_lists(self):
        import ast
        text=(v.ROOT/'notes'/'word-bases.tex').read_text(encoding='utf-8-sig')
        for module,key,n in [('Triples','catalogue',3),('Four','examples4',4)]:
            tuples=re.findall(r'\([0-9]+(?:,[0-9]+){'+str(n-1)+r'}\)',text)
            expected=v.literal(module,key)
            if n==4:
                expected=[w for w in expected if all(x.bit_count()==3 for x in w)]
            for w in expected:
                self.assertIn(w,[ast.literal_eval(t) for t in tuples])


    def test_signed_substitutions(self):
        import ast
        text=(v.ROOT/'notes'/'word-bases.tex').read_text(encoding='utf-8-sig')
        table=text.split('Local weights & Reference',1)[1].split(r'\bottomrule',1)[0]
        rows=[t for t in table.splitlines() if t.startswith('$(')]
        self.assertEqual(len(rows),2)
        paper=[]
        for row in rows:
            cells=[ast.literal_eval(x.strip().strip('$')) for x in row.rstrip('\\').split('&')]
            weights,ref,s1,alt,s2=cells
            self.assertEqual(sum(x!=y for x,y in zip(ref,alt)),1)
            for words,sign in ((ref,s1),(alt,s2)):
                self.assertEqual(tuple(x.bit_count() for x in words),weights)
                dt,db=v.check_basis(words)
                self.assertEqual(sign,db)
                self.assertEqual(dt,db*(-1)**(sum(weights)+3))
            paper.append((weights,ref,s1,alt,s2))
        chinese=(v.ROOT/'notes'/'权重分类.md').read_text(encoding='utf-8-sig')
        for weights,ref,s1,alt,s2 in paper:
            cells=[', '.join(map(str,a)) if isinstance(a,tuple) else str(a).replace('-','−')
                   for a in (weights,ref,s1,alt,s2)]
            self.assertIn('| '+' | '.join(cells)+' |',chinese)

    def test_degree_and_profile_counts(self):
        from math import comb,factorial
        text=(v.ROOT/'notes'/'word-bases.tex').read_text(encoding='utf-8-sig')
        grid=text.split('Rigid profiles & Lower & Upper',1)[1].split(r'\bottomrule',1)[0]
        rows=[tuple(map(int,re.findall(r'\d+',t))) for t in grid.splitlines() if t[:1].isdigit()]
        self.assertEqual([r[0] for r in rows],list(range(5,13)))
        fib=[0,1]
        for _ in range(12):
            fib.append(fib[-1]+fib[-2])
        for m,c,f,lo,hi in rows:
            self.assertEqual((c,f),(comb(2*m,m)//(m+1),fib[m+1]))
            self.assertEqual(lo,max(h+2*k for k in range(m//6+1) for h in range((m-6*k)//5+1)))
            self.assertEqual(hi,comb(m,2)-m//2)
        chinese=(v.ROOT/'notes'/'权重分类.md').read_text(encoding='utf-8-sig')
        for m in range(1,9):
            c=comb(2*m,m)//(m+1)
            self.assertIn(f'| {m} | {c} | {fib[m+1]} | {c-fib[m+1]} | {factorial(m)} |',chinese)
        self.assertIn('H(97)=4754',text)
        self.assertEqual(1+97+comb(97,2),4754)

    def test_constant_and_linear_terms(self):
        # For every aligned set through arity six, insert a 1 at the front
        # of each eligible word and isolate the second-state contribution.
        from itertools import product
        from profiles import canonical
        checked=0
        for m in range(2,7):
            for b in product(*(range(j,m) for j in range(m))):
                w=[canonical(i,a) for i,a in enumerate(b)]
                mat=[v.blocks(x,m) for x in w]
                s=v.det(mat)
                self.assertEqual(abs(s),1)
                for i,x in enumerate(w):
                    if b[i]==m-1:
                        continue
                    next_row=v.blocks((1<<x.bit_length())+x,m)
                    delta=[a-c for a,c in zip(next_row,mat[i])]
                    response=v.det(mat[:i]+[delta]+mat[i+1:])
                    self.assertEqual(response,-s if b[i]==i else -2*s)
                    checked+=1
        self.assertGreater(checked,2000)

    def test_browser_counts_by_first_piece(self):
        from math import comb, factorial
        from csv import DictReader
        from collections import Counter
        # A first piece of length k is counted by C_(k-1). It has two
        # displayed variants precisely when k >= 3. The suffix is free.
        C=[comb(2*i,i)//(i+1) for i in range(13)]
        V,R=[1],[1]
        for n in range(1,13):
            V.append(sum(C[k-1]*(1+(k>=3))*V[n-k] for k in range(1,n+1)))
            R.append(sum(R[n-k] for k in (1,2) if k<=n))
        with (v.ROOT/'evidence'/'profiles.csv').open(encoding='utf-8-sig',newline='') as f:
            totals=Counter()
            for row in DictReader(f):
                m=int(row['arity'])
                totals[m,'feasible']+=1
                totals[m,'rigid']+=int(row['rigid'])
                totals[m,'variants']+=int(row['generated'])
        for m in range(1,9):
            self.assertEqual((totals[m,'feasible'],totals[m,'rigid'],totals[m,'variants']),
                             (C[m],R[m],V[m]))
        run=json.loads((v.ROOT/'evidence'/'browser.json').read_text(encoding='utf-8-sig'))
        self.assertTrue(run['offline'])
        self.assertEqual((run['errors'],run['requests']),([],[]))
        from thresholds import counts
        info={m:(six,total) for m,_,_,six,_,total in counts(12)}
        self.assertEqual(run['profiles'],dict(feasible=sum(C[1:9]),rigid=sum(R[1:9]),variants=sum(V[1:9]),
                                              six=sum(info[i][0] for i in range(1,9)),
                                              examples=sum(info[i][1] for i in range(1,9))))
        self.assertEqual(run['extraProfiles'],[
            dict(m=m,feasible=C[m],unique=R[m],variants=V[m],aligned=factorial(m),
                 six=info[m][0],examples=info[m][1])
            for m in range(9,13)])
        self.assertEqual((sum(C[1:]),sum(V[1:])),(290511,749856))
        for doc in ['README.md','notes/REPLICATION.md']:
            s=(v.ROOT/doc).read_text(encoding='utf-8-sig')
            for x in (sum(C[1:]),sum(V[1:]),sum(val[1] for val in info.values())):
                self.assertIn(f'{x:,}',s)

    def test_proof_of_multiplicity_gap(self):
        from thresholds import FOUR,TRIPLES,EXCESS,inspect,counts
        import ast
        tex=(v.ROOT/'notes'/'word-bases.tex').read_text(encoding='utf-8-sig')
        zh=(v.ROOT/'notes'/'权重分类.md').read_text(encoding='utf-8-sig')
        on23=tex.split('A seventh solution,',1)[1].split(r'\end{array}',1)[0]
        row=re.search(r'\\mathrm\{codes\}\s*&(.+)',on23)[1]
        self.assertEqual(tuple(ast.literal_eval(t) for t in re.findall(r'\([0-9,]+\)',row)),FOUR)
        signs=[int(t) for t in re.search(r'\\det B &(.+)',on23)[1].strip().split('&')]
        for a,(quad,sign) in enumerate(zip(FOUR,signs,strict=True)):
            self.assertEqual([x.bit_count() for x in quad],[a,2,3,3])
            even=2*(2**a-1)
            self.assertTrue(any(t%2==0 and t!=even for t in quad))
            self.assertEqual(v.check_basis(quad)[1],sign)
            label=str(sign).replace('-','−')
            self.assertIn(f'| {a} | {even} | {", ".join(map(str,quad))} | {label} |',zh)
        on24=tex.split('How soon can seven bases be seen?',1)[1].split(r'\bottomrule',1)[0]
        data=[r for r in on24.splitlines() if r[:1].isdigit()]
        self.assertEqual(len(data),7)
        extras=[int(t) for t in re.search(r'e_j&([0-9&]+)',on24)[1].split('&')]
        self.assertEqual(tuple(extras),EXCESS)
        for pos,profile in ((1,(1,2,2)),(3,(2,2,2))):
            seen=set()
            for j,r in enumerate(data):
                cols=[f.strip().strip('$') for f in r.rstrip('\\').split('&')]
                self.assertEqual(int(cols[0]),j+1)
                if not cols[pos]:
                    self.assertEqual((pos,j,cols[pos+1]),(1,6,''))
                    continue
                w=ast.literal_eval(cols[pos])
                self.assertEqual(tuple(map(int.bit_count,w)),profile)
                v.check_basis(w)
                longest=max(w).bit_length()
                self.assertEqual(longest,int(cols[pos+1]))
                self.assertLessEqual(longest,3+EXCESS[j])
                if pos==3:
                    self.assertEqual(longest,3+EXCESS[j])
                seen.add(tuple(sorted(w)))
            self.assertEqual(seen,{tuple(sorted(w)) for w in TRIPLES[profile]})
        for m,c,r,s,g,n in counts(12):
            self.assertIn(f'| {m} | {c} | {r} | {s} | {g} |',zh)
        self.assertEqual(inspect((1,2,2,5,5,5))[:2],('7+',42))
        self.assertEqual(inspect((1,2,2,3,5,5))[:2],('6',6))
        self.assertEqual(inspect((2,2,2,5,5,5,8,8,8,11,11,11))[:2],('7+',2401))

    def test_witness_evaluation_from_source(self):
        from thresholds import family
        # Recompute selected examples by exact permutation counts, independently
        # of the two row recurrences. The four-row witnesses are small enough.
        for b in [(1,2,2),(2,2,2),(0,2,3,3),(1,2,3,3),(2,2,3,3)]:
            for w in family(b):
                gram=[[v.direct_count(i,j) for j in w] for i in w]
                self.assertEqual(v.det(gram),24 if len(b)==3 else 3456)

    def test_manifest_negative_controls(self):
        from integrity import check
        from hashlib import sha256
        with TemporaryDirectory() as td:
            root=Path(td)
            doc=root/'example.md'
            doc.write_bytes(b'example\n')
            digest=sha256(doc.read_bytes()).hexdigest()
            manifest=root/'SHA256SUMS.txt'
            line=f'{digest}  example.md\n'
            manifest.write_text(line,encoding='utf-8')
            self.assertEqual(check(root),1)
            doc.write_bytes(b'example.')
            with self.assertRaisesRegex(ValueError,'Checksum mismatch'):
                check(root)
            doc.write_bytes(b'example\n')
            for bad in ('',line*2,line.replace('example.md','../example.md'),
                        line.replace('example.md','X:/outside'),line[1:]):
                manifest.write_text(bad,encoding='utf-8')
                with self.assertRaises(ValueError):
                    check(root)

    def test_recursive_product_and_lean_csv(self):
        import csv
        from math import comb
        from thresholds import counts
        with (v.ROOT/'evidence'/'lean-profiles.csv').open(encoding='utf-8-sig',newline='') as f:
            tab=list(csv.reader(f))
        self.assertEqual(tab[0],['arity','profiles','unique','exactly_six','at_least_seven',
                                 'products','extras','examples'])
        grouped=[list(map(int,r)) for r in tab[1:]]
        self.assertEqual(len(grouped),12)
        # Count by a full decomposition into ordered pieces. Enumerate all
        # compositions of m via their cut sets rather than using the recursion.
        cat=lambda k:comb(2*k,k)//(k+1)
        for expected,row in zip(counts(12),grouped,strict=True):
            m,feasible,one,six,seven,total=expected
            P=0
            for cuts in range(1<<(m-1)):
                prod=1
                prev=0
                for end in range(1,m+1):
                    if end<m and not (cuts>>(end-1)&1):
                        continue
                    k=end-prev
                    prod*=1 if k<3 else 7*cat(k-1)-cat(k-2)
                    prev=end
                P+=prod
            self.assertEqual(row,[m,feasible,one,six,seven,P,total-P,total])
        totals=[sum(c) for c in zip(*grouped)]
        self.assertEqual(totals[1:],[290511,608,143,289760,5864776,64008,5928784])
        src=(v.ROOT/'notes'/'word-bases.tex').read_text(encoding='utf-8-sig')
        self.assertIn('Corollary 20.',src)
        self.assertIn('42 bases through 11 bits',src)
        self.assertIn('2401 through 17 bits',src)
        for doc in ['notes/REPLICATION.md','notes/权重分类.md']:
            text=(v.ROOT/doc).read_text(encoding='utf-8-sig')
            for x in totals[5:7]:
                self.assertIn(f'{x:,}',text)

    def test_ray_certificates_and_negative_controls(self):
        from directions import validated, load_records, density
        from generate_rays import inverse, sources
        from fractions import Fraction
        rows=load_records()
        markers=validated(rows)
        self.assertEqual(len(markers),47)
        self.assertEqual(tuple(sum(len(p)==m for p in markers) for m in range(5,12)),
                         (8,11,11,6,5,1,5))
        self.assertEqual(density(markers),
                         (Fraction(16963,131072),Fraction(262141,1048576),
                          Fraction(6806035849,6806085001)))
        for name,text in sources():
            self.assertEqual((v.ROOT/'lean/WordBases'/name).read_bytes(),text.encode())
        with self.assertRaisesRegex(ValueError,"signed B determinant"):
            validated([dict(rows[0],det_B='1')])
        with self.assertRaisesRegex(ValueError,"word data"):
            validated([dict(rows[0],width='1')])
        with self.assertRaisesRegex(ValueError,"nested"):
            validated([rows[0],rows[0]])
        for p,(r,s,w,d) in markers.items():
            # Check the inverse on the opposite side to the Lean checker.
            k=len(p)
            for t in (0,2):
                words=((1<<(s+t))+r,*w)
                a=inverse(words)
                cols=list(zip(*(v.blocks(x,k) for x in words)))
                self.assertEqual([[sum(x*y for x,y in zip(row,col)) for col in cols] for row in a],
                                 [[int(i==j) for j in range(k)] for i in range(k)])

    def test_paper_markers_and_parameter_rate(self):
        from directions import validated, load_records
        from packing import renewal
        from fractions import Fraction
        import ast
        data=validated(load_records())
        tex=(v.ROOT/'notes/word-bases.tex').read_text(encoding='utf-8-sig')
        tab=tex.split(r'Profile & $r$ & $s$ & Fixed codes & $\det B$',1)[1].split(r'\bottomrule',1)[0]
        listed={}
        for line in tab.splitlines():
            if not line.startswith('$('):
                continue
            p,r,s,w,d=[ast.literal_eval(t.strip().strip('$')) for t in line.rstrip('\\').split('&')]
            listed[p]=(r,s,w,d)
        self.assertEqual(listed,{p:r for p,r in data.items() if len(p)==5})
        length,bonus,rate=renewal(data)
        self.assertEqual(rate,(1+bonus)/length)
        self.assertGreater(rate,Fraction(1,14))
        for x in (length,bonus,rate):
            self.assertIn(r'\frac{'+str(x.numerator)+'}{'+str(x.denominator)+'}',tex)
        self.assertIn(r'\frac{5261}{5488}',tex)
        # Extract both tables from the manuscript, then solve the displayed
        # first-step equations independently by substitution into each state.
        from itertools import product
        eq=tex.split('229u={}&',1)[1].split(r'\end{align*}',1)[0].split('117248v={}&')
        states=list(product(range(2),range(3),range(3)))
        def get_values(block):
            return dict(zip(states,map(int,re.findall(r'\d+',block)),strict=True))
        u,w=map(get_values,eq)
        for a,b,c in states:
            L,V=32*229,0
            for x in range(6):
                counts=[a,b,c,x]
                vals=[i for i,n in enumerate(counts,1) for _ in range(n)]
                hit=any(all(vals.count(y)>=p.count(y) for y in set(p)) for p in listed)
                mass=1<<(max(0,4-x))
                if not hit:
                    key=min(b,1),c,min(x,2)
                    L+=mass*u[key]
                    V+=mass*w[key]
                elif b==2 and c and x>=3:
                    V+=mass*117248
            self.assertEqual((L,V),(32*u[a,b,c],32*w[a,b,c]))

    def test_arbitrary_placement_and_bounds(self):
        from directions import validated, load_records
        from packing import patterns,plan,construct
        from itertools import product
        data=validated(load_records())
        rules=patterns(data)
        twelve=(2,3,3,5,5,7,7,9,9,11,11,11)
        d,spans=plan(twelve,rules)
        self.assertEqual((d,spans), (1,((1,(1,2,4,4,6,6,8,8,10,10,10)),)))
        w=construct(twelve,spans,data,[0])
        self.assertEqual(w[0],14)
        v.check_basis(w)
        self.assertEqual(plan((2,2,4,4,6,6,8,8,8),rules),(0,()))
        four=(3,3,4,5,5,5,9,9,10,11,11,11)
        d,spans=plan(four,rules)
        self.assertEqual(d,4)
        seen=set()
        for args in product((0,1,35),repeat=4):
            w=construct(four,spans,data,args)
            v.check_basis(w)
            seen.add(frozenset(w))
        self.assertEqual(len(seen),81)
        n=451
        self.assertLessEqual((n+1)**2*(2*n+1)*5261**n,5488**n)
        self.assertGreater(n**2*(2*n-1)*5261**(n-1),5488**(n-1))

    def test_placement_counts_and_browser(self):
        from directions import validated,load_records,by_formula
        from packing import tally,HEADER
        import csv
        data=validated(load_records())
        rows=list(tally(data,20))
        self.assertEqual(rows[11],(12,208012,3071,193169,193170,11771,58786,58784,2))
        with (v.ROOT/'evidence/packing.csv').open(encoding='utf-8-sig',newline='') as f:
            table=csv.reader(f)
            self.assertEqual(next(table),HEADER)
            self.assertEqual(rows,[tuple(map(int,r)) for r in table])
        with (v.ROOT/'evidence/directions.csv').open(encoding='utf-8-sig',newline='') as f:
            table=csv.reader(f)
            next(table)
            self.assertEqual(list(by_formula(data,12)),[tuple(map(int,r)) for r in table])
        ui=json.loads((v.ROOT/'evidence/browser.json').read_text(encoding='utf-8-sig'))
        for entry,row in zip(ui['rayCounts'],rows[:12],strict=True):
            n,total,finite,_,inf,undecided,*_=row
            self.assertEqual((n,total,finite,inf,undecided),
                             (entry['m'],sum(entry['parameters']),entry['finite'],
                              entry['infinite'],entry['open']))
            self.assertEqual(entry['parameters'][0],finite+undecided)
        self.assertEqual(ui['rayCounts'][-1]['parameters'],[14842,166136,26740,293,1])
        tex=(v.ROOT/'notes/word-bases.tex').read_text(encoding='utf-8-sig')
        tab=tex.split('All feasible & Proved finite',1)[1].split(r'\bottomrule',1)[0]
        numbers=[tuple(map(int,re.findall(r'\d+',l))) for l in tab.splitlines() if l[:1].isdigit()]
        self.assertEqual(numbers,[(m,c,f,i,o) for m,c,f,_,i,o,*_ in rows if m in (5,9,12,20)])
        for file in ('README.md','notes/权重分类.md'):
            doc=(v.ROOT/file).read_text(encoding='utf-8-sig')
            for row in (rows[11],rows[19]):
                for i in (1,2,4,5):
                    self.assertIn(f'{row[i]:,}',doc)

    def test_exact_lists_and_length_chart(self):
        import csv
        from contextlib import redirect_stdout
        from io import StringIO
        from top_three import FIELDS,complete
        from thresholds import family
        from profiles import trailing
        with (v.ROOT/'evidence/exact-six.csv').open(encoding='utf-8-sig',newline='') as f:
            rows=list(csv.DictReader(f))
        self.assertEqual(len(rows),195)
        with redirect_stdout(StringIO()):
            self.assertEqual([list(x.values()) for x in rows],list(complete()))
        self.assertEqual(list(rows[0]),FIELDS)
        tex=(v.ROOT/'notes/word-bases.tex').read_text(encoding='utf-8-sig')
        table=tex.split('Profile & $L=6$',1)[1].split(r'\bottomrule',1)[0]
        paper={}
        for line in table.splitlines():
            if line.startswith('$('):
                name,*cols=line.rstrip('\\').split('&')
                paper[','.join(re.findall(r'\d+',name))]=list(map(int,cols))
        ui=json.loads((v.ROOT/'evidence/browser.json').read_text(encoding='utf-8-sig'))
        shown={x['b']:x['counts']+[x['total']] for x in ui['exactCounts']}
        self.assertEqual(shown,paper)
        expected={'1,2,2,5,5,5':(42,2,0),'1,2,2,4,5,5':(48,4,12),
                  '2,2,2,5,5,5':(49,1,0),'2,2,2,4,5,5':(56,2,14)}
        self.assertEqual(set(shown),set(expected))
        known=set()
        for label,(total,aligned,extra) in expected.items():
            b=tuple(map(int,label.split(',')))
            group=[r for r in rows if r['weights']==label.replace(',',' ')]
            self.assertEqual([int(r['number']) for r in group],list(range(1,total+1)))
            sizes=[]
            this=set()
            for r in group:
                w=tuple(map(int,r['codes'].split()))
                self.assertEqual(tuple(int(x,2) for x in r['bits'].split()),w)
                self.assertEqual(tuple(t.bit_count() for t in w),b)
                self.assertEqual(w,tuple(sorted(w,key=lambda t:(t.bit_count(),t))))
                self.assertEqual(len(set(w)),6)
                size=max(n.bit_length() for n in w)
                sizes.append(size)
                self.assertEqual(size,int(r['max_bits']))
                self.assertEqual(int(r['distinct_tails']),int(len(set(map(trailing,w)))==6))
                this.add(frozenset(w))
            self.assertEqual(len(this),total)
            self.assertEqual(sum(int(r['distinct_tails']) for r in group),aligned)
            self.assertEqual(min(sizes),6)
            self.assertEqual(shown[label],[sum(x<=L for x in sizes) for L in range(6,12)]+[total])
            base={frozenset(t) for t in family(b)}
            self.assertTrue(base<=this)
            self.assertEqual(len(this-base),extra)
            known.update(this)
        self.assertEqual(len(known),195)

    def test_six_transcripts_and_negative_controls(self):
        from top_three import compare_lean,run,STEPS,check_terminal
        tex=(v.ROOT/'notes/word-bases.tex').read_text(encoding='utf-8-sig')
        table=tex.split('Modulus $q$ & A & B',1)[1].split(r'\bottomrule',1)[0]
        nums=[list(map(int,re.findall(r'\d+',l))) for l in table.splitlines() if l[:1].isdigit()]
        self.assertEqual([tuple(l[:4]) for l in nums],[(i,*s) for i,s in enumerate(STEPS,1)])
        self.assertEqual(nums[-1][-2:],[0,12])
        header='stage,period,cutoff,modulus,equal,mixed'
        lines=[header]+[','.join(map(str,row)) for row in nums]
        compare_lean(lines,v.ROOT/'evidence/lean-six.log')
        ext=(v.ROOT/'evidence/top-three.log').read_text(encoding='utf-8-sig').splitlines()
        i,j=[n for n,s in enumerate(ext) if s==header]
        self.assertEqual(ext[i:i+13],lines)
        self.assertEqual(ext[j+12],lines[-1])
        self.assertEqual([s.rsplit(',',2)[0] for s in ext[j:j+13]],
                         [s.rsplit(',',2)[0] for s in lines])
        for h in [5,6]:
            self.assertIn(f'Height {h}: C++ block coordinates agree at every stage.',ext)
        good='\n'.join(lines+['cleared = true','checkedMix = true'])+'\n'
        with TemporaryDirectory() as tmp:
            path=Path(tmp)/'sample.log'
            path.write_bytes(good.encode('utf-16'))
            compare_lean(lines,path)
            for bad in [good.replace('cleared = true','cleared = false'),
                        good.replace('checkedMix = true','checkedMix = false'),
                        good.replace(',0,12\n',',1,12\n'),good.replace(lines[3]+'\n',''),
                        good+'unexpected\n']:
                self.assertNotEqual(good,bad)
                path.write_bytes(bad.encode())
                with self.assertRaises(ValueError):
                    compare_lean(lines,path)
        with self.assertRaisesRegex(ValueError,'operator period'):
            run(5,False,steps=[(1,1,5)])
        with self.assertRaisesRegex(ValueError,'unresolved mixed'):
            check_terminal(5,True,[((0,0,0,8),(0,)*5,(0,)*5)],8)
        with self.assertRaisesRegex(ValueError,'two exceptional'):
            check_terminal(5,True,[((0,)*4,(0,)*5,(0,)*5)],8)

    def test_ordinary_coefficients_by_polynomial_evaluation(self):
        from math import comb
        from top_three import ordinary,gapcode,STEPS
        from itertools import product
        # Expand R -> Y(R(Y+1)-R(Y)) by the binomial theorem in all
        # degrees, without truncating the intermediate polynomials.
        for h in range(2,7):
            for gaps in product(range(3),repeat=h):
                self.assertEqual(gapcode(gaps),v.code(gaps))
                r=[0,1]
                for bit in v.word(v.code(gaps)):
                    if bit=='1':
                        r=[0,*r]
                    else:
                        r=[0]+[sum(comb(j,i)*r[j] for j in range(i+1,len(r)))
                               for i in range(len(r)-1)]
                self.assertEqual(len(r),h+2)
                for m in (2,30,STEPS[-1][2]):
                    self.assertEqual(ordinary(gaps,m),tuple(t%m for t in r[:-4:-1]))

    def test_short_tables_and_browser(self):
        import short_pieces as q
        from contextlib import redirect_stdout
        from io import StringIO
        with redirect_stdout(StringIO()) as out:
            tables=q.results()
        for name,t in tables.items():
            self.assertEqual((q.EVIDENCE/name).read_text(encoding='utf-8-sig'),t)
        self.assertIn(out.getvalue(),(q.EVIDENCE/'short-pieces.log').read_text(encoding='utf-8-sig'))
        checks=json.loads((q.EVIDENCE/'browser.json').read_text(encoding='utf-8-sig'))['shortChecks']
        self.assertEqual(len(checks),20)
        for (m,c,k,d),r in zip(checks[1:],q.read('short-counts.csv'),strict=True):
            self.assertEqual((m,c),(int(r['arity']),int(r['witnesses'])))
            if m<=9:
                self.assertEqual((k,d),(c,int(r['short_profiles'])))
        tex=(v.ROOT/'notes/word-bases.tex').read_text(encoding='utf-8-sig')
        block=tex.split('Corollary 32 (with finite computation)',1)[1].split(r'\bottomrule',1)[0]
        entries=[[int(x) for x in re.findall(r'\d+',l)] for l in block.splitlines() if l[:1].isdigit()]
        rows=q.read('short-lengths.csv')
        self.assertEqual(entries,[[m,checks[m-1][3]]+[int(t['witnesses']) for t in rows
                          if int(t['arity'])==m and int(t['max_bits'])>=m-1] for m in (5,6,7,8,9)])

    def test_short_negative_controls(self):
        import short_pieces as q
        d,c,_=q.counts()
        small={2:[(0,1),(1,2)],3:q.initial(3),4:q.initial(4)}
        clean=q.family(5,small)
        with self.assertRaisesRegex(ValueError,'duplicate'):
            q.audit(5,clean[:-1]+clean[:1],d,c,small)
        with self.assertRaisesRegex(ValueError,'word order'):
            q.audit(5,[tuple(reversed(clean[0]))]+clean[1:],d,c,small)
        with self.assertRaisesRegex(ValueError,'offset'):
            q.tails(1)
        with self.assertRaisesRegex(ValueError,'weight or repetition'):
            q.audit(5,[tuple([0]*5)]+clean[1:],d,c,small)
        self.assertTrue(q.short((2,2,2,5,5,5,8,8,8)))
        self.assertFalse(q.short((2,2,4,4,6,6,8,8,8)))

    def test_error_and_propagation(self):
        import short_pieces as q
        _,c,_=q.counts()
        for delta in (0,1,2,37,10**500):
            s=[0,0,2,16,130+delta]
            for m in range(5,21):
                s.append(s[-1]+s[-2]+15*s[-3])
            self.assertEqual(s[5:10],[176+delta,546+2*delta,2672+18*delta,
                                           5858+35*delta,16720+83*delta])
            for m in range(4,21):
                self.assertEqual(s[m]>c[m],delta>0)
        for j in range(2,18):
            s=[0,0,2,16,130]
            for m in range(5,21):
                s.append(s[-1]+s[-2]+(15+(j==m-3))*s[-3])
                self.assertEqual(s[m]>c[m],j+3<=m)

    def test_descent_tables_and_paper(self):
        import seven as q
        counts, groups, residues = q.read_tables()
        self.assertEqual(len(q.validate(counts, groups, residues, q.finals_lean())), 19)
        text=(q.ROOT/'notes/word-bases.tex').read_text(encoding='utf-8-sig')
        table=text.split('Nineteen classes and one last test}',1)[1].split(r'\bottomrule',1)[0]
        actual=[[int(x) for x in re.findall(r'\d+',l)] for l in table.splitlines() if l[:1].isdigit()]
        expected=[[i,*stage]+[counts[h,s,i][1] for h in (6,7) for s in ('equal','mixed')]
                  for i,stage in enumerate(q.STAGES,1)]
        self.assertEqual(actual,expected)
        self.assertIn(str(q.SCREEN),text)
        self.assertEqual({d%32 for h in (6,7) for d in residues[h,'mixed']},{17})
        self.assertEqual({d%81 for d in residues[7,'equal']},{28,55})
        log=(q.EVIDENCE/'seven.log').read_text(encoding='utf-8-sig')
        for h in (6,7):
            for lang in ('cpp','rust'):
                self.assertIn(f'height {h}, {lang}: every stage, checksum and final class agrees',log)

    def test_descent_negative_controls(self):
        import seven as q
        counts, groups, residues = q.read_tables()
        lean=q.finals_lean()
        k=(7,'equal')
        with self.assertRaisesRegex(ValueError,'missing class'):
            q.validate(counts,{**groups,k:groups[k][1:]},residues,lean,False)
        with self.assertRaisesRegex(ValueError,'duplicate'):
            q.validate(counts,{**groups,k:[groups[k][1]]+groups[k][1:]},residues,lean,False)
        with self.assertRaisesRegex(ValueError,'Lean list differs'):
            q.validate(counts,groups,residues,lean[::-1],False)
        with self.assertRaisesRegex(ValueError,'wrong final residue'):
            q.validate(counts,groups,{**residues,k:[1]*14},lean,False)
        with self.assertRaisesRegex(ValueError,'invalid period'):
            q.periods(q.STAGES[:-1]+((2160,4,2592),))
        # At cutoff five, 4 would have a second lift to 2164.
        x,y,z=groups[6,'mixed'][0]
        fake=((0,0,0,0,0,4),y,z)
        with self.assertRaisesRegex(ValueError,'another lift'):
            q.check_end(6,'mixed',[fake],(1,1,q.fingerprint(fake)))

    def test_gap_sharp_examples(self):
        import seven as q
        for h in range(2,29):
            def coords(code):
                return v.blocks(((code+1)<<(h-2))-1,h+1)[-3:][::-1]
            y,z=coords(6),coords(10)
            self.assertEqual([v.det([coords(x),y,z]) for x in (1,3,5,9)],[-3,-1,1,5])
            for w in (1,3,5,6,9,10):
                gaps=tuple(len(s) for s in bin(w)[2:].split('1')[1:])+(0,)*(h-2)
                low=w==1
                self.assertEqual(tuple(coords(w)),q.columns((0,)*int(low)+gaps,low))

    def test_gap_affine_and_rows(self):
        from itertools import combinations
        # Using block coordinates directly, independently of the paired gap proof.
        for h in range(2,7):
            fixed=[i for i in range(1,129) if i.bit_count()==h]
            suffix=[i for i in range(1,33) if i.bit_count()==h-1]
            def row(x):
                return v.blocks(x,h+1)[-3:][::-1]
            rows={x:row(x) for x in fixed}
            for x in suffix:
                seq=[row((1<<(x.bit_length()+i))+x) for i in range(6)]
                for y,z in combinations(fixed,2):
                    def det(r):
                        return v.det([r,rows[y],rows[z]])
                    q=det(row(x))
                    base=det(seq[0])
                    units=[]
                    for i,r in enumerate(seq):
                        value=det(r)
                        self.assertEqual(value,q+2**i*(base-q))
                        if abs(value)==1:
                            self.assertLessEqual(2**i,abs(q)+1)
                            units.append(i)
                    self.assertLessEqual(len(units),2)
                    if len(units)==2:
                        self.assertIn(units,([0,1],[1,2]))
                        self.assertEqual(abs(q),3)

    def test_eight_archive_and_paper(self):
        import eight as q
        from collections import Counter
        raw=(q.EVIDENCE/q.CAPTURE).read_text(encoding='ascii')
        counts,groups,left=q.validate(raw,redo_first=False)
        table,rows=q.crosscheck(counts,groups,left,redo_first=False)
        self.assertEqual([len(groups[k]) for k in ('equal','mixed')],[197,4])
        self.assertEqual([len(left[k]) for k in ('equal','mixed')],[52,0])
        self.assertTrue(all((d,e)!=(1,1) for _,_,d,e in rows))
        residues=Counter(e for _,_,d,e in rows if d==1)
        tex=(v.ROOT/'notes/word-bases.tex').read_text(encoding='utf-8-sig')
        block=tex.split('A further descent and the last 52 classes}',1)[1].split(r'\pp',1)[0]
        self.assertEqual(sorted(residues.items()),
                         [(int(r),int(n)) for r,n in re.findall(r'(\d+)\^\{\((\d+)\)\}',block)])
        paper=[list(map(int,l.rstrip('\\').split('&'))) for l in block.splitlines()
               if l[:1].isdigit() and '&' in l]
        self.assertEqual(paper,[[i,p,c,table['equal',i][1],table['mixed',i][1],
                                 sum(table[s,i][0] for s in q.SHAPES)]
                                for i,(p,c,_) in enumerate(q.PLAN,1)])
        self.assertIn(f'{q.JOINT}=2592'+r'\cdot2161',block)

    def test_eight_new_partition(self):
        import eight
        def read(name):
            return (v.ROOT/'evidence'/name).read_text(encoding='utf-8-sig')
        raw = read('eight-repeat.txt')
        self.assertEqual(eight.read_batches(raw,16), eight.read_batches(read('eight-batches.txt')))
        log = read('eight-recheck.log')
        for lang in ('cpp','rust'):
            self.assertEqual(re.findall(lang+r' batch (\d+)/16 recomputed',log),
                             [str(i) for i in range(1,17)])
            self.assertIn(lang+' all stages and both lists agree',log)
        with self.assertRaisesRegex(ValueError,'capture out of order'):
            eight.read_batches(raw.replace('=== cpp 1 16 ===','=== cpp 2 16 ==='),16)

    def test_eight_batch_negative_controls(self):
        import eight as q
        raw=(q.EVIDENCE/q.CAPTURE).read_text(encoding='ascii')
        for a,b,err in [
            ('=== cpp 0 128 ===','=== cpp 1 128 ===','capture out of order'),
            ('shard,mixed,0,128','shard,mixed,0,127','wrong shard'),
            ('mixed,10,2160,4,6919599367','mixed,10,2160,4,6919599368','modulus'),
            ('mixed,7,180,4,3435561,','mixed,7,180,4,3435561,-','out-of-range'),
            ('shard,mixed,0,128,1525','shard,mixed,0,128,1526','incomplete step-three'),
            ('2626065,2942','2626065,2941','different prefix'),
            ('133396,19246','133396,19245','two exhaustive searches differ'),
            ('class,equal,','class,equal,0,','truncated triple')]:
            with self.subTest(change=a):
                self.assertIn(a,raw)
                with self.assertRaisesRegex(ValueError,err):
                    q.read_batches(raw.replace(a,b,1))
        with self.assertRaisesRegex(ValueError,'period|unexpected plan'):
            q.periods(q.PLAN[:-1]+((2160,5,2162),))

    def test_eight_lift_and_residue_negative_controls(self):
        import eight as q
        raw=(q.EVIDENCE/q.CAPTURE).read_text(encoding='ascii')
        counts,groups,left=q.read_batches(raw)
        altered=groups.copy()
        altered['equal']=groups['equal']*2
        with self.assertRaisesRegex(ValueError,'duplicate candidate'):
            q.crosscheck(counts,altered,left,False)
        # Give the forged representative its own valid checksum.
        x,y,z=groups['equal'][0]
        forged=((4,)+x[1:],y,z)
        altered['equal']=sorted([forged]+groups['equal'][1:])
        n,m,_=counts['equal',10]
        other=counts.copy()
        other['equal',10]=n,m,sum(map(q.fingerprint,altered['equal']))&q.MASK
        with self.assertRaisesRegex(ValueError,'another lift'):
            q.crosscheck(other,altered,left,False)
        with self.assertRaisesRegex(ValueError,'step eleven differs'):
            q.crosscheck(counts,groups,dict(left,equal=left['equal'][1:]),False)

    def test_transfer_and_probability_negative_controls(self):
        import boundary as q
        import contextlib,io
        out=io.StringIO()
        with contextlib.redirect_stdout(out):
            q.main()
        self.assertEqual(out.getvalue(),(q.DATA/'boundary.log').read_text(encoding='utf-8-sig'))
        _,local=q.data_from_words()
        table=q.linear_table(local)
        law=q.law(table)
        tex=(v.ROOT/'notes/word-bases.tex').read_text(encoding='utf-8-sig')
        for before,after in [('90.53','90.52'),('308 & 148','308 & 149'),
                             ('2530 & 3795','2531 & 3795')]:
            with self.assertRaisesRegex(ValueError,'paper'):
                q.check_paper(tex.replace(before,after),table,law)
        self.assertEqual(sum(mass for _,mass,_,_ in law),6561)
        self.assertTrue(309**3-309**2*100-309*100**2 < 17*100**3)
        self.assertTrue(3**3-3**2-3==15)

    def check_transcript(self, program, logfile):
        from contextlib import redirect_stdout
        from io import StringIO
        capture = StringIO()
        with redirect_stdout(capture):
            program()
        self.assertEqual(capture.getvalue().strip(),
                         (v.ROOT/'evidence'/logfile).read_text(encoding='utf-8-sig').strip())

    def test_odd_paths(self):
        import odd_paths as op
        self.check_transcript(op.main, 'odd-paths.log')
        self.assertTrue(op.admissible(*op.trace((7,7))))
        self.assertFalse(op.admissible(*op.trace((7,7,8))))
        self.assertEqual(op.inspect(*op.trace((7,)),16), (29,5,3))

    def test_odd_path_controls(self):
        import odd_paths as op
        with self.assertRaisesRegex(ValueError, 'small normal'):
            op.inspect(*op.trace((7,)),22)
        paper=(v.ROOT/'notes/word-bases.tex').read_text(encoding='utf-8-sig')
        rows,_=op.results()
        with self.assertRaisesRegex(ValueError, 'paper trace'):
            op.check_paper(rows,paper.replace('15489 & 7347','15488 & 7347'))

    def test_two_zero_proofs(self):
        import short_words as sw
        self.check_transcript(sw.main, 'short-words.log')
        self.assertEqual(sw.sign_tests(),(16,2,16))
        self.assertEqual(sw.small_box(),[(1,1,1,-4)])
        for h in (2,3,6,10):
            a,b,c=sw.catalogue(h,3)
            self.assertEqual((len(a),len(b),len(c),len(b&c)),(5,4,4,3))

    def test_two_zero_controls(self):
        import short_words as sw
        from unittest.mock import patch
        with patch.object(sw,'pivot',lambda d,v: 2*v*v+(3-2*d)*v+1-d):
            with self.assertRaisesRegex(ValueError,'polynomial identity'):
                sw.sign_tests()
        with self.assertRaisesRegex(ValueError,'negative coefficients'):
            sw.nonnegative(sw.Poly({(2,0):1,(1,1):-1}),'control')
        def read(f):
            return (v.ROOT/f).read_text(encoding='utf-8-sig')
        paper=read('notes/word-bases.tex')
        near=read('lean/WordBases/NearLists.lean')
        four=read('lean/WordBases/SecondLists.lean')
        with self.assertRaisesRegex(ValueError,'paper list'):
            sw.check_sources(paper.replace('(9,10,12)','(9,10,13)'),near,four)
        with self.assertRaisesRegex(ValueError,'Lean list'):
            sw.check_sources(paper,near.replace('{5,6,20}','{5,6,10}'),four)

    def test_single_offsets(self):
        import single as one
        from collections import Counter
        import base64
        chart = json.loads((v.ROOT/'evidence/single-browser.json').read_text(encoding='utf-8-sig'))
        self.assertTrue(chart['offline'])
        self.assertFalse(chart['errors'] or chart['requests'])
        self.assertEqual(chart['records'],320072)
        text = (v.ROOT/'single.html').read_text(encoding='utf-8-sig')
        self.assertNotIn('<script src=',text)
        raw = base64.b64decode(text.split('type="application/octet-stream">',1)[1].split('<',1)[0],
                               validate=True)
        data = one.read_list(one.read('single-lists.csv'))
        self.assertEqual(len(raw),chart['bytes'])
        self.assertEqual(raw,b''.join(bytes(ids) for n in data for ids in data[n]))
        for n, table in data.items():
            ledger = chart['totals'][n-1]
            rows = one.pool(n)
            births=Counter(one.earliest([rows[j] for j in key]) for key in table)
            self.assertEqual([births[i] for i in range(max(births)+1)],ledger['chart'])
            self.assertEqual(ledger['count'],len(table))
            self.assertEqual(ledger['later'],len(table)-births[0])
        self.assertEqual(chart['totals'][7]['chart'],[289598,777,115,58,8,2,0,1])
        self.assertEqual(sum(q['profiles'] for q in chart['totals']),2055)
        self.assertEqual(sum(q['later'] for q in chart['totals']),1040)

    def test_single_paper(self):
        import single as one
        from math import comb
        paper=(v.ROOT/'notes/word-bases.tex').read_text(encoding='utf-8-sig')
        section=paper.split(r"\head{Proposition 43",1)[1]
        for line in one.read('single-counts.csv').splitlines()[1:]:
            n,size,subsets,profiles,zero,last,limit,arrivals=line.split(',')
            self.assertEqual(int(subsets),comb(int(size),int(n)))
            later=', '.join(arrivals.split()[1:]) or '---'
            self.assertIn(' & '.join([n,size,profiles,zero,last,later])+r'\\',section)
        self.assertIn('101841441273',section)
        self.assertIn('466566802',section)
        self.assertIn(str(one.false_positive()),section)
        self.assertIn('320072',section)
        self.assertIn('1040',section)
        work=one.read('single-work.csv').splitlines()
        self.assertEqual(len(work),17)
        totals=[1,2,8,41,306,2619,26536,290559]
        for n in one.WIDTHS:
            for lang in one.LANGS:
                item,=[x for x in work if x.startswith(f'{n},{lang},')]
                _,_,visits,raw,exact=item.split(',')
                self.assertEqual(int(exact),totals[n-1])
                self.assertEqual(int(raw)-int(exact),int(n==8 and lang=='rust'))
                self.assertEqual(len(visits.split()),n+1)
                self.assertIn(f'{lang} {n} exact list agrees',one.read('single.log'))

    def test_single_actual_words(self):
        import single as one
        sizes={n:0 for n in one.WIDTHS}
        for line in one.read('single-arrivals.csv').splitlines()[1:]:
            n,m,weights,zeros,words,sign=line.split(',')
            n,m=int(n),int(m)
            sizes[n]+=1
            labels=list(zip(map(int,weights.split()),map(int,zeros.split()),strict=True))
            codes=[one.code(i,k,m) for i,k in labels]
            self.assertEqual(codes,list(map(int,words.split())))
            self.assertTrue(any(x%2==0 for x in codes))
            self.assertEqual(int(sign),one.det([v.blocks(x,n+m)[m:] for x in codes]))
            self.assertEqual([one.code(i,k,m+1) for i,k in labels],[2*x+1 for x in codes])
        self.assertEqual(list(sizes.values()),[0,0,0,0,1,8,70,961])
        for n in range(1,6):
            self.assertEqual(len(one.exact_small(n)),[1,2,8,41,306][n-1])

    def test_single_controls(self):
        import single as one
        log='width,2,3\nset,0,1\nvisited,1,2,2\nhits,1\n'
        self.assertEqual(one.records(2,log),({(0,1)},(1,2,2)))
        for a,b in [('hits,1','hits,2'), ('set,0,1','set,1,1'),
                    ('set,0,1','set,0,3'), ('1,2,2','1,2')]:
            with self.assertRaises(ValueError):
                one.records(2,log.replace(a,b))
        with self.assertRaisesRegex(ValueError,'birth offset'):
            one.read_list('width,offset,row_ids,det\n2,1,0 1,1\n')
        with self.assertRaisesRegex(ValueError,'offset too small'):
            one.code(4,11,6)
        d=one.false_positive()
        self.assertNotEqual(abs(d),1)
        self.assertEqual(d%(2**31-1),1)
        with self.assertRaisesRegex(ValueError,'catalogue disagreement'):
            one.verify_report(8,'cpp',{one.EXCEPTION},(),{8:{}})

    def test_few_shape_and_labels(self):
        import few
        c=(0,2,4,4,4,6,6)
        self.assertEqual(list(few.pieces(c)),[(0,1,'equal'),(1,5,'twin'),(5,7,'equal')])
        self.assertEqual(few.classify(c),2)
        pairs=[((7,47,127,191,223,511,767),(1,-1,1)),
               ((7,31,127,191,239,511,767),(-1,1,-1))]
        self.assertEqual([few.certify(c,w,3) for w in few.witnesses(c)],pairs)
        for labels,(codes,_) in zip(few.witnesses(c),pairs):
            out,_=few.certify(c,labels,64)
            self.assertEqual(out,tuple(((x+1)<<61)-1 for x in codes))
        self.assertEqual(few.certify((0,),((0,0),),0),((0,),(1,1,1)))

    def test_few_invalid_data(self):
        import few
        for c in [(),(-1,), (True,), (0,0), (1,2), (2,1,2), (0,1.0)]:
            with self.assertRaises(ValueError):
                few.classify(c)
        for args in [(2,3,0),(1,-1,2),(1,0,-1)]:
            with self.assertRaisesRegex(ValueError,'invalid label'):
                few.word(*args)
        for n in (0,-1):
            with self.assertRaises(ValueError):
                few.profile_counts(n)
        for labels in [((1,0),(1,0)),((0,0),(1,1))]:
            with self.assertRaisesRegex(ValueError,'wrong rows'):
                few.certify((1,1),labels,0)
        with self.assertRaisesRegex(ValueError,'nonunit'):
            few.certify((1,1),((1,0),(1,2)),1)

    def test_few_small_exhaustion(self):
        import few
        from itertools import product,combinations
        from collections import Counter
        for n in range(1,5):
            for m in (0,1,3):
                for c in few.profiles(n):
                    groups=[tuple(combinations(range(h+m+1),r)) for h,r in Counter(c).items()]
                    valid=set()
                    for block in product(*groups):
                        tags=tuple(zip(c,(t for group in block for t in group)))
                        rows=[v.blocks(few.word(h,k,m),n+m)[m:] for h,k in tags]
                        if abs(v.det(rows))==1:
                            valid.add(tags)
                    self.assertEqual(min(len(valid),3),few.classify(c))
                    self.assertTrue(set(few.witnesses(c))<=valid)
                    if len(valid)<=2:
                        self.assertEqual(set(few.witnesses(c)),valid)

    def test_few_count_recurrence(self):
        import few
        from math import comb
        u,w=[1],[0]
        for n in range(1,65):
            w.append(sum(w)+sum(u[:max(n-3,0)]))
            u.append(sum(u))
            count=comb(2*n,n)-comb(2*n,n-1)
            self.assertEqual(few.profile_counts(n),(count,u[n],w[n],count-u[n]-w[n]))
        self.assertEqual(few.profile_counts(8),(1430,128,48,1254))
        self.assertEqual((few.EV/'few-counts.csv').read_text(encoding='utf-8-sig'),few.csv_text())

    def test_few_three_and_products(self):
        import few,slots
        c=(1,2,2)
        sols=slots.extra(c,slots.by_slots(3)[c])
        codes={(1,3,6),(2,3,5),(2,3,6),(2,5,6)}
        for m in (0,1,9):
            self.assertEqual({few.certify(c,t,m)[0] for t in sols},
                             {tuple(((x+1)<<m)-1 for x in row) for row in codes})
        for profile,expected in [((1,2,2,4,5,5),(16,True)),((1,3,3,3,5,7,7,7),(4,True)),
                                 ((2,3,3,3),(7,True)),((1,2,2,5,6,6,6),(28,True)),
                                 ((1,2,3,3),(4,False))]:
            self.assertEqual(slots.bound(profile),expected)
            self.assertEqual(few.classify(profile),3)
        self.assertEqual(dict(few.reported())[(2,3,3,3)],(7,7,0))
        self.assertEqual(dict(few.reported())[(2,2,3,4,4)],(16,17,1))

    def test_few_volume_and_skipped_columns(self):
        from math import comb
        for k in [(0,),(1,),(5,),(0,1,3),(3,1,0),(1,2,3),(2,2,3),(4,7,8,16),(0,1,2,3,4,6)]:
            s=len(k)
            a=[[comb(h+1,j) for j in range(1,s+2)] for h in k]
            d=v.det([row[:-1] for row in a])
            e=v.det([row[:-2]+row[-1:] for row in a])
            gap=sum(k)-s*(s-1)//2
            self.assertEqual((s+1)*e,gap*d)
            for u in range(5):
                x,y=u+1,comb(u+1,2)
                self.assertEqual(v.det([[0]*(s-1)+[x,y]]+a),(-1)**(s-1)*(x*e-y*d))
            if k==(3,1,0):
                self.assertEqual((d,e),(-4,-1))
            if k==(2,2,3):
                self.assertEqual((d,e),(0,0))

    def test_few_slot_enumeration(self):
        import slots,few
        from math import factorial
        for n in range(1,7):
            by_weight=slots.by_slots(n)
            self.assertEqual(sum(map(len,by_weight.values())),factorial(n))
            self.assertEqual(set(by_weight),set(few.profiles(n)))
            for c,assigned in by_weight.items():
                self.assertEqual(slots.slot_count(c),len(assigned))
                expanded=slots.extra(c,assigned)
                self.assertEqual(slots.bound(c)[0],len(expanded))
                self.assertTrue(set(few.witnesses(c))<=expanded)

    def test_few_transcripts(self):
        import few
        keys=['profiles','complete','completeSets','sets']
        ui=json.loads((few.EV/'few-browser.json').read_text(encoding='utf-8-sig'))
        self.assertTrue(ui['offline'])
        self.assertFalse(ui['errors'] or ui['requests'])
        self.assertEqual([sum(t[k] for t in ui['totals']) for k in keys],[2055,659,3107,48337])
        self.assertEqual([ui['countsThrough'],len(ui['sizes']),int(ui['largeCount'])],[64,13,9**23])
        rows=(few.EV/'slots.log').read_text(encoding='utf-8-sig').splitlines()
        self.assertEqual(len(ui['totals']),8)
        for i,t in enumerate(ui['totals'],1):
            ref=rows[i].split(',')
            self.assertEqual([t['width']]+[t[k] for k in keys],list(map(int,ref[:5])))
            self.assertEqual(t['sha256'],ref[-1])
        for name,q in [('few.log','23713 witness sets: 68645'),('few-12.log','290511 witness sets: 861039')]:
            log=(few.EV/name).read_text(encoding='utf-8-sig')
            for text in (q,'including row labels: 335','offsets 0 and 7: 11150','light rows: 12869'):
                self.assertIn(text,log)

    def test_few_source_and_paper(self):
        note=(v.ROOT/'notes/one-or-two.tex').read_text(encoding='utf-8-sig')
        self.assertEqual(note.count(r'\sect{'),7)
        for key in ('Theorem A.', 'Theorem B.', 'AI assistance.', r'\tag{3}',
                    '7,\\ 31,\\ 127,\\ 191,\\ 239,\\ 511,\\ 767',r'290\,511'):
            self.assertIn(key,note)
        self.assertTrue((v.ROOT/'output/pdf/one-or-two.pdf').read_bytes().startswith(b'%PDF-'))
        page=(v.ROOT/'few.html').read_text(encoding='utf-8-sig')
        self.assertIn("default-src 'none'",page)
        self.assertNotIn('<script src=',page)
        self.assertNotIn('fetch(',page)

    def test_few_lean_audit(self):
        audit=(v.ROOT/'lean/Audit.lean').read_text(encoding='utf-8-sig')
        checks=re.findall(r'^#check (.+)$',audit,re.M)
        axioms=re.findall(r'^#print axioms (.+)$',audit,re.M)
        self.assertEqual(checks,axioms)
        self.assertEqual(len(checks),3741)
        for target in ['single_unique_iff','single_two_iff','twin_list','twin_three','twin_count',
                       'few_stable','few_count','two_count','unique_count','single_product',
                       'pascal_gap','skip_minor','light_abs','late_needs_three']:
            self.assertIn('WordBases.Pieces.WindowPoly.'+target,checks)

    def test_three_count_by_first_piece(self):
        import three
        # (9) for two primes. Each length admits one whole flat head.
        unique, twin, triple = [1], [0], [0]
        for n in range(1,65):
            unique.append(sum(unique))
            twin.append(sum(twin)+sum(unique[:max(0,n-3)]))
            triple.append(sum(triple)+2*sum(unique[:max(0,n-5)]))
            total,u,v2,v3,rest=three.counts(n)
            self.assertEqual((u,v2,v3),(unique[n],twin[n],triple[n]))
            self.assertEqual(total,u+v2+v3+rest)
            if n>=2:
                self.assertEqual(v3,2*twin[n-2])
            if n>=6:
                self.assertEqual(u+v2+v3,3*(n+8)*2**(n-6))
        self.assertEqual(three.counts(12),(208012,2048,1280,512,204172))
        self.assertEqual(three.counts_csv(),(three.EV/'three-counts.csv').read_text(encoding='utf-8-sig'))

    def test_three_short_direct_words(self):
        import three
        from itertools import combinations
        # Work at offset 2. Generate all bit strings with a given weight
        # and at most one zero, and test the original block determinant.
        def codes(h):
            r=h+2
            return [i for i in range(2**(r+1)) if i.bit_count()==r]
        for n,q,cap,amount in [(4,1,5,7),(4,2,5,9),(5,1,6,5),(5,2,6,5)]:
            c=three.local_profile(n,q)
            self.assertEqual(three.max_node(n,q),cap)
            self.assertEqual(three.bound(c),(amount,True))
            retained=set()
            rows={i:v.blocks(i,n+2)[2:] for h in set(c) for i in codes(h)}
            for light in combinations(codes(2),q):
                for heavy in combinations(codes(n-1),n-q):
                    if abs(v.det([rows[i] for i in light+heavy]))==1:
                        retained.add(light+heavy)
            self.assertEqual(len(retained),amount)
            self.assertEqual(retained,{three.certify(c,tuple(zip(c,k)),2)[0]
                                       for k in three.enumerate_nodes(n,q)})
        self.assertEqual(three.short_csv(),(three.EV/'three-short.csv').read_text(encoding='utf-8-sig'))

    def test_three_two_holes_and_shift(self):
        import three
        from itertools import combinations
        for n in range(6,19):
            for q in (1,2):
                c=three.local_profile(n,q)
                tags=set(three.examples(c))
                self.assertEqual(three.bound(c),(3,True))
                expected=set()
                for lights in combinations((1,2,3),q):
                    missing={n-3+u for u in lights}
                    k=tuple(u-1 for u in lights)+tuple(i-1 for i in range(1,n+1) if i not in missing)
                    expected.add(tuple(zip(c,k)))
                self.assertEqual(tags,expected)
                for t in tags:
                    base=three.certify(c,t,0)[0]
                    shift=three.certify(c,t,8)[0]
                    self.assertEqual(shift,tuple((x+1)*256-1 for x in base))

    def test_three_extreme_and_interior_scores(self):
        import three
        from math import comb
        from itertools import combinations
        pairs=list(combinations((1,2,3),2))
        def pair(n,a,b,u,w):
            f=three.response
            return f(n,u,a)*f(n,w,b)-f(n,w,a)*f(n,u,b)
        for d,lo,hi in [(7,2,10),(8,5,5),(9,5,14),(10,7,14)]:
            va=[abs(three.response(d-1,u,a)) for a in range(3,d-3) for u in (1,2,3)]
            vb=[abs(pair(d,a,d,u,w)) for a in range(3,d-3) for u,w in pairs]
            self.assertEqual((min(filter(bool,va)),min(filter(bool,vb))),(lo,hi))
        for n in range(6,65):
            x=n-3
            p,q,r,s=comb(n-2,2),comb(n-3,2),comb(n-1,2),(n-2)*(n-5)//2
            first=[[three.response(n,w,a) for w in (1,2,3)] for a in (1,2,n-2,n-1,n)]
            self.assertEqual(first,[[x+1,x,x],[p,s,q],[1,-x,q],[0,-1,x],[0,0,1]])
            second=[[pair(n,a,b,u,w) for u,w in pairs] for a,b in
                    [(1,2),(1,n-1),(1,n),(2,n),(n-3,n),(n-2,n-1),(n-2,n),(n-1,n)]]
            self.assertEqual(second,[[-r,-p,x],[-(x+1),x*(x+1),x*(x+1)],[0,x+1,x],
                                     [0,p,s],[0,x+1,-s],[-1,x,-p],[0,1,-x],[0,0,-1]])
            for a in range(1,n+1):
                for u,mul,mod in ((1,1,5),(2,3,4),(3,2,9)):
                    self.assertEqual((three.response(n,6,a)-mul*three.response(n,u,a))%mod,0)

    def test_three_span_scaled_and_signs(self):
        from itertools import combinations
        from math import comb, factorial
        witnessed=False
        for s in range(1,6):
            for nodes in combinations(range(1,s+5),s):
                def matrix(js):
                    return [[comb(x,j) for j in js] for x in nodes]
                js=list(range(1,s+1))
                d=v.det(matrix(js))
                self.assertGreaterEqual(d,comb(nodes[-1],s))
                for j in js:
                    for r in (s+1,s+2,s+3):
                        sub=v.det(matrix([r if h==j else h for h in js]))
                        self.assertEqual((factorial(r)//factorial(j)*sub)%d,0)
                        witnessed|=sub%d!=0
        self.assertTrue(witnessed,'dropping the scale should fail on at least one example')

    def test_three_products_and_lower_bounds(self):
        import few, three
        first=(2,2,5,5,5,5)
        second=(2,5,5,5,5,5)
        both=first+tuple(6+h for h in second)
        self.assertEqual(three.bound(both),(9,True))
        self.assertEqual(len(set(three.aligned(both))),9)
        for tag in three.aligned(both):
            three.certify(both,tuple(zip(both,tag)),3)
        c=(0,3,3,6,6,6,6,8,8)
        self.assertEqual(list(three.parts(c)),[(0,(0,),'equal'),(1,first,'three'),(7,(1,1),'equal')])
        self.assertEqual(three.bound(c),(3,True))
        for tag in three.examples(c):
            labels=tuple((h-1,k) for h,k in tag[1:7])
            self.assertEqual(three.certify(c,tag,3)[0][1:7],three.certify(first,labels,4)[0])
        # Here four is a genuine lower bound and seven is the actual count.
        c=(1,2,3,3)
        self.assertEqual(three.bound(c),(4,False))
        self.assertEqual(dict(few.reported())[c],(7,7,0))
        self.assertEqual(len(set(three.examples(c))),4)
        self.assertEqual(three.bound((1,2,2,5,6,6,6)),(28,True))

    def test_three_controls(self):
        import three
        from unittest.mock import patch
        for c in [(),(1,),(1,0),(1,1,1),(2,1,2),(False,),(0,1.0)]:
            with self.assertRaises(ValueError):
                three.bound(c)
            with self.assertRaises(ValueError):
                list(three.examples(c))
        for n,q in [(3,2),(6,0),(7,3)]:
            with self.assertRaises(ValueError):
                three.local_profile(n,q)
        for lim in (0,5):
            with self.assertRaises(ValueError):
                list(three.examples((0,),lim))
        with patch.object(three,'response',return_value=0):
            with self.assertRaisesRegex(ValueError,'disagreement with full determinant'):
                three.hole_check(6)
        c=(2,2,5,5,5,5)
        with self.assertRaises(ValueError):
            three.certify(c,tuple(zip(c,(0,1,0,1,2,3))),0)

    def test_three_paper_example(self):
        import three
        c=(2,2,5,5,5,5)
        sign=(-1,1,-1)
        rows={(15,23,127,191,223,251):sign,(15,27,127,191,223,247):(1,-1,1),
              (23,27,127,191,223,239):sign}
        self.assertEqual(dict(three.certify(c,t,2) for t in three.examples(c)),rows)
        tex=(v.ROOT/'notes/three-solutions.tex').read_text(encoding='utf-8-sig')
        self.assertEqual(tex.count(r'\sect{'),11)
        for row,ds in rows.items():
            self.assertIn('&'.join(map(str,row+(ds[1],))),tex)
        for k in ('Theorem 1.',r'\tag{9}',r'\fref{single\_three\_iff}', 'AI assistance.',
                  r'\caseA_4&3&5&40&7&7',r'\caseB_4&2&5&60&9&9',
                  r'\caseA_5&4&6&60&5&5',r'\caseB_5&3&6&120&5&5'):
            self.assertIn(k,tex)
        self.assertTrue((v.ROOT/'output/pdf/three-solutions.pdf').read_bytes().startswith(b'%PDF-'))

    def test_three_transcripts(self):
        import three
        ui=json.loads((three.EV/'few-browser.json').read_text(encoding='utf-8-sig'))
        self.assertEqual([ui['endChecks'],ui['shortLists']],[162,26])
        self.assertIn('function drawHoles()', (v.ROOT/'few.html').read_text(encoding='utf-8-sig'))
        for fn,stats in [('three.log','23713 witness sets: 90727'),
                         ('three-12.log','290511 witness sets: 1144255')]:
            log=(three.EV/fn).read_text(encoding='utf-8-sig')
            for item in [stats,'7 9 5 5','23940 2912 595','by labels: 359',
                         'four initial solutions: 1040','offsets 0 and 7: 14542']:
                self.assertIn(item,log)
            for line in log.splitlines():
                if line[0].isdigit():
                    n,*counts=map(int,line.split())
                    self.assertEqual(three.counts(n),tuple(counts))

    def test_three_lean_targets(self):
        audit=(v.ROOT/'lean/Audit.lean').read_text(encoding='utf-8-sig')
        checks=re.findall(r'^#check (.+)$',audit,re.M)
        self.assertEqual(len(set(checks)),len(checks))
        for target in ['volume_span','scaled_minor','first_dvd','second_dvd','missing_det',
                       'missing_product','volume_ends','first_match','second_match','mono_list',
                       'double_list','mono_short_4','double_short_4','mono_short_5','double_short_5',
                       'single_three_iff','single_three_all','three_iff_le','prime_sum','three_count',
                       'three_vs_two','three_stable','late_needs_four','atMostThree_count']:
            self.assertIn('WordBases.Pieces.WindowPoly.'+target,checks)

    def test_fixed_prefix_generation(self):
        import fixed as f, fixed_again as g
        obj = json.loads((v.ROOT/'evidence/fixed-pieces.json').read_bytes())
        self.assertEqual((len(obj), sum(len(z['intervals']) for z in obj)), (22, 92))
        expect = {tuple(r['prefix']): r['slots'] for r in obj}
        self.assertEqual(expect, g.prefixes())
        self.assertEqual(sorted(f.prefixes()), sorted(expect.items()))
        for p, slots in expect.items():
            q, h = len(p), p[-1]
            self.assertGreaterEqual(slots, 1+q*(h+1-q))
            self.assertLessEqual(h+1, slots)
            self.assertEqual(sorted(f.light_options(p)), sorted(g.lights(p)))
            for n in (h+2, 31, 128, 256, 10000):
                self.assertEqual(f.cost(n,p), g.budget(n,p))
                self.assertLessEqual(f.cost(n,p), n**(slots-1))
        # Independently assign unused slots to each group in all small profiles.
        for p in expect:
            sets = {()}
            for i, h in enumerate(p):
                step = set()
                for used in sets:
                    for j in range(h+1):
                        if j not in used and (not i or p[i-1] != h or j > used[-1]):
                            step.add(used+(j,))
                sets = step
            self.assertEqual(len(sets), expect[p])
        for k in range(1,8):
            self.assertEqual(dict(f.prefixes(k)), {p:b for p,b in expect.items() if b <= k})

    def test_fixed_partial_volume_and_gaps(self):
        import fixed as f, fixed_again as g
        from itertools import combinations
        from math import comb
        # The first hole has volume 6, not a divisor of 20.
        # Adding the next hole gives volume 20. Early divisibility pruning loses this set.
        self.assertEqual((f.cost(5,(1,2)), f.volume(4,(2,)), f.volume(5,(2,3))), (20,6,20))
        self.assertIn((5,(2,3)), set(f.candidates(5,(1,2))))
        self.assertIn((1,4,5), set(g.nodes(3,20)))
        for d in range(1,10):
            for s in range(1,d+1):
                for x in combinations(range(1,d+1),s):
                    holes = tuple(t for t in range(1,d+1) if t not in x)
                    D = v.det([[comb(y,j+1) for j in range(s)] for y in x])
                    self.assertEqual(D, f.volume(d,holes))
                    self.assertGreaterEqual(D, comb(x[-1],s))
                    prev = 1
                    for i,t in enumerate(holes,1):
                        self.assertGreaterEqual(D, comb(s+1,t-i+1))
                        cur = f.volume(s+i,holes[:i])
                        self.assertGreaterEqual(cur,prev)
                        prev = cur
                    self.assertEqual(prev,D)

    def test_fixed_inverse_pascal(self):
        import fixed as f, fixed_again as g
        from itertools import combinations
        from math import comb
        # Include low and high holes, dependent rows, external nodes and terminal padding.
        for n,p in [(3,(1,)),(5,(1,2)),(6,(2,2,3)),(7,(1,4,4,4))]:
            s = n-len(p)
            for x in list(f.light_options(p))[:3]:
                lr = [[comb(w,h+1-j) if j <= h else 0 for j in range(n)] for h,w in zip(p,x)]
                d = n+2
                for y in combinations(range(1,d+1),s):
                    holes = tuple(t for t in range(1,d+1) if t not in y)
                    direct = v.det(lr+[[comb(w,n-j) for j in range(n)] for w in y])
                    self.assertEqual(abs(direct), abs(f.minor(n,p,x,d,holes)))
                    cols = [t for t in holes if t <= n]
                    reduced = [[g.low(n,h,w,t) for t in cols] for h,w in zip(p,x)]
                    reduced.extend([[comb(w,t)*comb(w-t-1,n-t) for t in cols] for w in y if w>n])
                    self.assertEqual(abs(direct), abs(v.det(reduced)))
                    self.assertEqual(g.unit(reduced), abs(direct)==1)

    def test_fixed_sign_guards(self):
        import fixed as f, fixed_again as g
        from collections import Counter
        from math import comb
        fun = lambda n: (n-f.START)**3+5*(n-f.START)+2
        cs = f.newton(fun,3)
        for t in (0,1,2,91,1000000):
            self.assertEqual(fun(f.START+t), sum(a*comb(t,j) for j,a in enumerate(cs)))
        self.assertEqual([f.sign(c) for c in ((0,), (1,), (-1,), cs, (-2,0,-1))],
                         ['zero','unit','unit','excluded','excluded'])
        with self.assertRaisesRegex(ValueError, 'degree'):
            f.newton(fun,2)
        for cs in ((2,-1),(0,3),(-1,-1),(-5,1)):
            with self.assertRaisesRegex(ValueError,'undecided'):
                f.sign(cs)
        with self.assertRaisesRegex(ValueError,'division'):
            f.exact(6,5)
        # An untested shift could skip the isolated unit at X=4.
        with self.assertRaisesRegex(ArithmeticError,'exceptional unit'):
            g.reject((5,-1),1,Counter())
        with self.assertRaisesRegex(ArithmeticError,'exceptional unit'):
            g.reject((3,2),2,Counter())
        counts = Counter()
        self.assertGreater(g.reject((27,-10,1),1,counts), 0)
        self.assertEqual(counts['translated'],1)
        self.assertEqual(g.shift((27,-10,1),5),(2,0,1))

    def test_fixed_all_masks_and_ninth(self):
        import nine, fixed_counts as c
        from itertools import combinations
        from few import certify
        tests, marks, winners, eligible, first = nine.build()
        self.assertEqual((len(tests),eligible,first,len(winners)), (91,19,19,9))
        for j,(p,d,u) in enumerate(tests):
            self.assertEqual(d[u],1)
            self.assertGreater(p,1)
            for label,row in nine.rows.items():
                dot = sum(a*b for a,b in zip(d,row))
                self.assertEqual(bool(marks[label] & (1<<j)), dot%p==0)
        self.assertEqual(nine.lean(),(v.ROOT/'lean/WordBases/NineData.lean').read_text(encoding='utf-8-sig'))
        def mark(group):
            bits = (1<<len(tests))-1
            for x in group:
                bits &= marks[x]
            return bits
        left = [(t,mark(t)) for x in nine.L for y in combinations(nine.M,3) for t in [(x,)+y]]
        right = [(r,mark(r)) for r in combinations(nine.H,4)]
        self.assertEqual(len(left)*len(right),217800)
        self.assertEqual({l+r for l,a in left for r,b in right if not a&b}, set(winners))
        seed = (1,4,4,4,7,7,7,7)
        a,b = set(c.resolve(seed)),set(c.resolve(seed,1))
        self.assertEqual((len(a),len(b)),(8,9))
        self.assertLess(a,b)
        self.assertEqual({tuple((h,k+1) for h,k in z) for z in b},set(winners))
        self.assertEqual(certify(seed,(b-a).pop(),1), ((5,31,47,62,255,383,447,507),(-1,1,-1)))
        self.assertEqual(set(c.resolve(seed,40320)), b)

    def test_fixed_local_offsets_and_validation(self):
        import fixed_counts as c
        seed = (1,4,4,4,7,7,7,7)
        self.assertEqual(c.resolve((),123), ((),))
        self.assertIsNone(c.resolve((0,)+tuple(1+h for h in seed)))
        self.assertIsNone(c.resolve(seed+tuple(8+h for h in seed)))
        for m in (0,1,100):
            self.assertEqual(len(c.resolve(seed+(8,),m)), 8+(m>0))
            self.assertEqual(len(c.resolve((1,3,3,3,6,9,9,9,9,9),m)), 6)
            self.assertEqual(len(c.resolve((1,4,4,4,8,8,8,8,8),m)),8)
            self.assertIsNone(c.resolve((1,4,7,7,7,7,7,7),m))
            self.assertIsNone(c.resolve((8,)+(9,)*9,m))
        for profile,m in [((1,0),0),((2,1,2),0),((0,1),-1),((True,1),0),((0,),1.5)]:
            with self.assertRaises(ValueError):
                c.resolve(profile,m)

    def test_fixed_finite_and_tail_ledgers(self):
        import fixed as f, fixed_again as g, fixed_counts as c
        import csv
        def read(name):
            with (f.EVIDENCE/name).open(encoding='utf-8-sig',newline='') as stream:
                return list(csv.DictReader(stream))
        rows = read('fixed-finite.csv')
        self.assertEqual(len(rows),5504)
        self.assertEqual(sum(int(r['heavy_sets'])*int(r['light_sets']) for r in rows),803085)
        pairs = set()
        for r in rows:
            p = tuple(map(int,r['prefix'].split()))
            n = int(r['width'])
            pairs.add((p,n))
            wins = g.canonical(c.local(p,n,10**8))
            self.assertEqual(r['sha256'],g.stamp(wins))
            self.assertEqual(int(r['initial']),sum(t==0 for t,x,b in wins))
            self.assertEqual(int(r['late']),sum(t>0 for t,x,b in wins))
        self.assertEqual(pairs,{(p,n) for p in c.data() for n in range(p[-1]+2,256)})
        tail = read('fixed-tail.csv')
        self.assertEqual(len(tail),22)
        self.assertEqual([sum(int(r[k]) for r in tail) for k in
                          ('pruned','patterns','zero','unit','excluded')],[4996,1725,2814,141,24910])
        for r in tail:
            p = tuple(map(int,r['prefix'].split()))
            self.assertEqual(int(r['unit']),len(c.local(p,10**9,0)))
            self.assertEqual(int(r['patterns'])*int(r['light_sets']),
                             sum(int(r[x]) for x in ('zero','unit','excluded')))
        for file,keys in [('fixed-census',['803085','27865','24910']),
                          ('fixed-again',['444424','31675','28414','evaluations: 157','5504']),
                          ('fixed-nine',['91 tests','1400 and 7560','NineData.lean matches']),
                          ('fixed-counts',['2055','23713','3688','28940'])]:
            text = (f.EVIDENCE/(file+'.log')).read_text(encoding='utf-8-sig')
            for key in keys:
                self.assertIn(key,text)

    def test_fixed_heads_series_and_leading_terms(self):
        import fixed_counts as c
        from fractions import Fraction
        from math import comb, factorial, prod
        from collections import Counter
        result = json.loads((c.EVIDENCE/'fixed-series.json').read_bytes())
        self.assertEqual(result,c.series())
        for k,info in enumerate(result,1):
            t = c.omega(k)
            prime_expansion = [(),(2,),(3,),(2,2),(5,),(2,3),(7,),(2,2,2)][k-1]
            self.assertEqual(t,len(prime_expansion))
            def H(p):
                return 2*sum(Fraction(a,2**i) for i,a in enumerate(result[p-1]['head']))
            lead = Fraction(1,2**(t+1))*prod(H(p)**r/factorial(r)
                                            for p,r in Counter(prime_expansion).items())
            for name in ('zero','positive'):
                entry = info[name]
                self.assertEqual(entry['start'],1 if k==1 else 2*k)
                self.assertEqual(entry['order'],t+1)
                R, P, d = entry['numerator'], entry['polynomial'], entry['divisor']
                self.assertEqual(len(P),t+1)
                self.assertEqual(Fraction(P[-1],d),lead)
                for n in (*range(25),127,129,1024,10000):
                    exact = sum(u*comb(n-i+t,t)*2**(n-i) for i,u in enumerate(R) if i<=n)
                    self.assertEqual(exact,c.coeff(entry,n))
                    poly = sum(a*n**j for j,a in enumerate(P))*2**n
                    if n >= entry['start']:
                        self.assertEqual(poly, d*exact)
                    if n == entry['start']-1:
                        self.assertNotEqual(poly,d*exact)
        self.assertEqual([c.coeff(result[-1][s],16) for s in ('zero','positive')],[40353,40225])

    def test_fixed_paper_tables(self):
        import fixed as f, fixed_counts as c
        from itertools import groupby
        note = (v.ROOT/'notes/fixed-multiplicity.tex').read_text(encoding='utf-8-sig')
        self.assertEqual(note.count(r'\sect{'),21)
        self.assertEqual(re.findall(r'\\tag\{(\d+)\}',note),[str(j) for j in range(1,22)])
        self.assertTrue((v.ROOT/'output/pdf/fixed-multiplicity.pdf').read_bytes().startswith(b'%PDF-'))
        self.assertIn('AI assistance.',note)
        self.assertIn(r'explicitly assume \fref{SmallPieces}',note)
        table = note.split('Multiplicities, in order of width',1)[1].split(r'\bottomrule',1)[0]
        def row_text(xs):
            return ','.join(str(x) if n==1 else str(x)+'^'+str(n) for x,g in groupby(xs)
                            for n in [len(list(g))])
        rows = [re.sub(r'[\s$\\]','',x) for x in table.splitlines() if '&' in x]
        expected = []
        for p,a in sorted(f.prefixes()):
            scores = []
            for n in range(p[-1]+2,c.data()[p][-1][0]+1):
                z, u = len(c.local(p,n,0)),len(c.local(p,n,1))
                self.assertIn(u-z,(0,1))
                scores.append(str(z)+('^+' if z<u else ''))
            expected.append(f'{row_text(p)}&{a}&{p[-1]+2}&'+','.join(scores))
        self.assertEqual(rows,expected)
        def term(x):
            out = ''
            for j,a in enumerate(x):
                if a:
                    out += ('-' if a<0 else '+' if out else '')
                    out += (str(abs(a)) if abs(a)>1 or j==0 else '')
                    out += ('' if not j else 'z' if j==1 else 'z^'+(str(j) if j<10 else '{'+str(j)+'}'))
            return out
        for row in c.series():
            k = row['k']
            pattern = 'A_'+str(k)+'='+term(row['head'])
            self.assertIn(pattern, note.replace('&','').replace(' ',''))
            entry = row['positive']
            P = entry['polynomial']
            formula = ''
            for j in reversed(range(len(P))):
                a = P[j]
                if a:
                    formula += ('-' if a<0 else '+' if formula else '')
                    formula += (str(abs(a)) if abs(a)>1 or not j else '')
                    formula += ('' if not j else 'n' if j==1 else 'n^'+str(j))
            adj = row['zero']['polynomial'][0]-P[0]
            if adj:
                formula += '+'+str(adj)+'[m=0]'
            self.assertIn(f"{k} & {entry['start']} & {entry['divisor']} & $"+formula+'$',note)

    def test_fixed_readers_and_formal_scope(self):
        root = v.ROOT
        html = (root/'fixed.html').read_text(encoding='utf-8-sig')
        self.assertIn("default-src 'none'",html)
        for bad in ('<script src=','fetch(','<link rel="stylesheet"'):
            self.assertNotIn(bad,html)
        for key,name in [('tableData','pieces'),('seriesData','series')]:
            payload = html.split('id="'+key+'">',1)[1].split('</script>',1)[0]
            self.assertEqual(json.loads(payload),json.loads((root/('evidence/fixed-'+name+'.json')).read_bytes()))
        audit = json.loads((root/'evidence/fixed-browser.json').read_bytes())
        self.assertEqual(audit['profileAudit'],dict(profiles=2055,small=708,changes=1,tests=5013))
        self.assertEqual((audit['countAudit'],audit['links'],audit['requests'],audit['errors']),(129,'file',[],[]))
        scope = (root/'lean/WordBases/SmallChanges.lean').read_text(encoding='utf-8-sig')
        self.assertIn('def SmallPieces : Prop :=',scope)
        for name in ('sharp_if_small','growing_iff','eight_loss_formula'):
            self.assertIn('theorem '+name+' (cert : SmallPieces)',scope)
        source = (root/'lean/Audit.lean').read_text(encoding='utf-8-sig')
        for key in ('uniform_stability','small_stability','factor_sum','factor_stable',
                    'degree_lower','slots_le','heavy_dvd','vacancy_lower','cost_choose',
                    'quadratic_node','Eight.initial_list','Nine.complete_list','many_growing',
                    'extension_counts','newton_guard','newton_no_unit','newton_constant',
                    'sharp_if_small','growing_iff','eight_loss_formula'):
            name = 'WordBases.Pieces.WindowPoly.'+key
            for verb in ('#check ','#print axioms '):
                self.assertEqual(source.splitlines().count(verb+name),1)

    def test_spare_grids_and_indices(self):
        import csv
        import interpolation as u
        with (v.ROOT/'evidence/interpolation.csv').open(encoding='utf8') as f:
            rows = [list(map(int,row)) for row in list(csv.reader(f))[1:]]
        self.assertEqual(rows[:10],u.run(9))
        self.assertEqual([sum(col) for col in zip(*rows)][1:],[16384,294912,15,106,16278,272])
        for Y,idx in [((0,1,2,5,6),(50,5)),((0,1,4,5),(20,10)),((0,2,3),(3,1)),
                      ((0,6),(6,3)),((0,4,5,6),(20,5))]:
            for shift in (0,-9,10**20,-10**30):
                self.assertEqual(u.indices(Y,shift),idx)
            self.assertEqual(u.complement(Y,len(Y)),idx[1])
        self.assertEqual(u.all_degrees(7),(449,6734))

    def test_spare_cubic_and_unbounded(self):
        import interpolation as u
        for M,values in [(6,[6,3,1]),(10,[10,5,5,5,1])]:
            for d,val in enumerate(values,1):
                self.assertEqual(u.complement((0,M),d),val)
        self.assertEqual(u.powers(),(320,5000))
        for a,b in [(2,3),(2,5),(4,3),(9,2),(5,7),(8,9),(25,27)]:
            M = a*b
            Y = tuple(y for y in range(M+1) if y not in (1,a,b))
            self.assertEqual(len(Y),M-2)
            self.assertEqual(u.complement(Y,M-1),1)
            self.assertGreater(u.complement(Y,M-2),1)

    def test_spare_negative_controls(self):
        import interpolation as u
        self.assertEqual(u.binomials(-3,6),[1,-3,6,-10,15,-21])
        for grid in ((),(1,1),(2,1),(1,3,2)):
            with self.assertRaises(ValueError):
                u.indices(grid,0)
        for Y,D in [((0,3),0),((2,4),2),((0,1),2)]:
            with self.assertRaises(ValueError):
                u.complement(Y,D)
        self.assertTrue(u.frontier((0,1,2,5,6),5))
        with self.assertRaises(ValueError):
            u.frontier((0,1,2,5,6),1)

    def test_path_paper_words(self):
        import paths as p
        E,Y = (2,4,5,6,8),(2,4,6,9)
        self.assertEqual(p.unpack(9,E,Y),(2,2,(1,3,5),(2,4,7)))
        self.assertEqual(p.from_chain(2,(1,3,5),(2,4,7)),((1,3,7),(3,4,6)))
        self.assertEqual(p.to_chain((1,3,7),(3,4,6)),(2,(1,3,5),(2,4,7)))
        self.assertEqual(p.pack(9,2,2,(1,3,5),(2,4,7)),(E,Y))
        tex=(v.ROOT/'notes/adjacent-layers.tex').read_text(encoding='utf8')
        rows = [(int(h),int(x),w) for h,x,w in re.findall(
            r'^([78]) & (\d) & \\fref\{([01]+)\}',tex,re.M)]
        self.assertEqual([(h,x) for h,x,_ in rows],[(7,x) for x in E]+[(8,y) for y in Y])
        for h,x,w in rows:
            self.assertEqual((w.count('1'),w.count('0'),1+w.index('0')),(h,1,x))
        self.assertEqual(p.det([p.row(9,0,h,x) for h,x,_ in rows]),2)
        self.assertIsNone(p.unpack(9,(2,3,4,5,8),Y))
        self.assertEqual(p.absolute(9,0,(2,3,4,5,8),Y),0)

    def test_path_offset_example(self):
        import paths as p
        p.offset_example()
        E,Y = (1,4,6),(3,5,6)
        orig = [p.row(6,1,4,x) for x in E]+[p.row(6,1,5,y) for y in Y]
        reduced = [[0]+[p.choose(x,j) for j in range(1,6)] for x in E]
        reduced += [[p.choose(y,j) for j in range(1,7)] for y in Y]
        self.assertEqual((p.det(orig),p.det(reduced)),(1,-1))
        tex=(v.ROOT/'notes/adjacent-layers.tex').read_text(encoding='utf8')
        section=tex.split(r'\sect{14 ')[1].split(r'\sect{15 ')[0]
        matrices = re.findall(r'\\bmat\{([^}]*)\}',section)
        found=[[[int(x) for x in row.split('&')] for row in block.strip().split('\\\\')]
               for block in matrices]
        self.assertEqual(found,[orig,reduced])
        with self.assertRaises(ValueError):
            p.unpack(6,E,Y)

    def test_path_zero_and_invalid(self):
        import paths as p
        for n in range(1,12):
            self.assertEqual(p.pack(n,n,0,(),()),(tuple(range(1,n)),(n,)))
            self.assertEqual(p.absolute(n,0,tuple(range(1,n)),(n,)),n)
            self.assertEqual(p.absolute(n,0,(),tuple(range(1,n+1))),1)
            self.assertEqual(p.expected(n-1,0),1)
        for args in [(2,(),()),(2,(2,),(1,)),(2,(),(2,2)),(3,(0,),(1,2)),(2,(),(2,1))]:
            with self.assertRaises(ValueError):
                p.unpack(*args)
        for args in [(1,2,0,(),()),(2,1,1,(0,),(1,)),(2,1,2,(1,),(1,))]:
            with self.assertRaises(ValueError):
                p.pack(*args)
        for args in [(2,-1,1,1),(2,0,0,2),(1,0,-1,1)]:
            with self.assertRaises(ValueError):
                p.row(*args)
        for d,e in [((1,2),(1,3)),((1,),(2,3)),((0,),(1,)),((2,1),(1,2))]:
            with self.assertRaises(ValueError):
                p.to_chain(d,e)

    def test_path_series_and_limits(self):
        import paths as p
        from fractions import Fraction
        from math import comb
        # Multiply the two-variable unit table by the proposed denominator squared.
        def u(n,h):
            return p.expected(n-1,h-1) if n>=h>=1 else 0
        kernel = {(0,0):1,(1,0):-2,(2,0):1,(1,1):-1}
        def apply(f,n,h):
            return sum(c*f(n-i,h-j) for (i,j),c in kernel.items())
        source = {(1,1):1,(2,1):-1}
        target = lambda n,h: source.get((n,h),0)
        counts = [0]
        for n in range(1,70):
            for h in range(n+3):
                actual = apply(lambda i,j:apply(u,i,j),n,h)
                wanted = apply(target,n,h)+{(3,2):1,(4,2):-1}.get((n,h),0)
                self.assertEqual(actual,wanted)
            counts.append(sum(u(n,h) for h in range(1,n+1)))
            if n>=5:
                self.assertEqual(counts[n],6*counts[n-1]-11*counts[n-2]+6*counts[n-3]-counts[n-4])
        self.assertEqual(counts[1:12],[1,2,6,18,53,154,443,1264,3582,10092,28291])
        # Rational brackets for the mixed limiting unit probability.
        for n in range(70,2001):
            counts.append(6*counts[n-1]-11*counts[n-2]+6*counts[n-3]-counts[n-4])
        c = Fraction(counts[-1],sum(counts))
        self.assertTrue(Fraction(618,1000) < c < Fraction(619,1000))
        for k in (0,1,3,9):
            n = 100000
            def tail(a):
                z = n-k+1-a
                return comb(z+2*k,2*k+1)+k*comb(z+2*k-1,2*k+1)
            self.assertEqual(tail(1)-tail(2),p.expected(n-1,k))
            for i in range(1,4):
                ratio = Fraction(tail(i*n//4+1),tail(1))
                self.assertLess(abs(ratio-Fraction(4-i,4)**(2*k+1)),Fraction(1,1000))

    def test_path_ledger_and_moves(self):
        import paths as p
        import csv
        ledger = json.loads((v.ROOT/'evidence/path-lists.json').read_bytes())
        self.assertEqual(ledger['adjacent']['B_determinants'],478192)
        self.assertEqual(ledger['positive_offset']['counts'],[65,66])
        self.assertEqual(ledger['maps']['contractions'],43906)
        self.assertEqual(ledger['one_light']['tests'],122349)
        self.assertEqual(p.maps_check(6)['pairs'],sum(p.choose(2*m,m) for m in range(7)))
        self.assertEqual(p.edge_check(2,0)['units'],1)
        with (v.ROOT/'evidence/path-histogram.csv').open(encoding='utf8') as f:
            data = list(csv.DictReader(f))
        for r in data:
            n,q,h,a,count=[int(r[key]) for key in ('N','light_rows','heavy_rows','magnitude','sets')]
            self.assertEqual(n,q+h)
            k=h-1
            if a>0:
                mark=int(r['gap_index'])
                self.assertTrue(0<=mark<=k)
                self.assertEqual(count,p.choose(n-a+k-int(mark>0),2*k))
            else:
                self.assertEqual(r['gap_index'],'')
                self.assertEqual(count,p.choose(n-1,k)*p.choose(n,h)-
                                 sum(p.expected(n-i,k) for i in range(1,q+2)))
        self.assertEqual(sum(int(r['sets']) for r in data if int(r['magnitude'])>0),68016)

    def test_path_formal_scope(self):
        src = (v.ROOT/'lean/Audit.lean').read_text(encoding='utf-8-sig').splitlines()
        log=(v.ROOT/'evidence/replay.log').read_text(encoding='utf-8-sig')
        for name in ('Edge.all_offsets','Edge.full_list','Edge.count','Edge.outside',
                     'Path.distribution','Path.support','Path.unique_max','Path.tails','Path.singular',
                     'Path.level_contraction','Path.preserves','Path.count_gap','Path.count_moves',
                     'Path.move_uniform','Spare.completion_iff','Spare.interpolation_iff','Spare.degree_iff',
                     'Spare.beyond','Spare.system_iff','Spare.last_iff','Spare.power_sharp','Spare.unbounded'):
            full='WordBases.Pieces.WindowPoly.'+name
            self.assertEqual(src.count('#check '+full),1)
            self.assertEqual(src.count('#print axioms '+full),1)
            self.assertIn("'"+full+"' depends on axioms:",log)
        for leaf in ('SpareSharp','PathRefined','EdgeAll'):
            self.assertIn('public import WordBases.'+leaf,
                          (v.ROOT/'lean/WordBases.lean').read_text(encoding='utf-8-sig'))
        for name in ('interpolation','adjacent-layers'):
            tex=(v.ROOT/('notes/'+name+'.tex')).read_text(encoding='utf8')
            self.assertIn(r'pdfauthor={}',tex)
            self.assertIn(r'\head{AI assistance.}',tex)
            self.assertIn(r'\end{document}',tex)
        self.assertIn('A094864',tex)

    def test_path_offline_reader(self):
        html = (v.ROOT/'path.html').read_text(encoding='utf-8-sig')
        self.assertIn("default-src 'none'",html)
        for bad in ('<script src=','fetch(','<link rel="stylesheet"','eval('):
            self.assertNotIn(bad,html)
        data = json.loads((v.ROOT/'evidence/path-browser.json').read_bytes())
        self.assertEqual((data['requests'],data['errors'],data['protocol']),([],[],'file:'))
        self.assertGreaterEqual(data['maps'],1000)
        self.assertGreaterEqual(data['grids'],500)
        self.assertGreaterEqual(data['sets'],10000)
        self.assertGreaterEqual(data['edge'],1000)

    def test_replay_summary_and_main_results(self):
        log=(v.ROOT/'evidence'/'replay.log').read_text(encoding='utf-8-sig')
        fresh=(v.ROOT/'evidence'/'fresh.log').read_text(encoding='utf-8-sig')
        for item in ['OK  913 modules','OK  5332 named theorems','WordBases: 4497 theorem roots',
                     'Export verified: 5332 theorem roots','OK  6 checkers accepted the export.']:
            self.assertIn(item,log)
        self.assertIn('fresh exited 0',fresh)
        for name in ['Window.no_slide_all','Window.first_gap_count','Window.two_gaps',
                     'Pieces.product','Pieces.Short.finite_fiber','Pieces.closed_at','Pieces.exact_step',
                     'Pieces.witness_lower','Pieces.error_identity','Pieces.tight_iff',
                     'Pieces.excess_counts','Pieces.all_caps','Profiles.closed_count','Profiles.unique_count','Profiles.multiple_count',
                     'Profiles.second','Profiles.cutoff_iff','Profiles.sharp','Tiles.isolated_iff',
                     'Tail.minor_iff','Runs.distinct_count','Runs.profile_iff','six_iff','growth',
                     'Multiplicity.gap','Multiplicity.threshold','Multiplicity.sharp','Multiplicity.six_iff',
                     'Multiplicity.six_count','Multiplicity.seven_count','Multiplicity.many.product',
                     'Multiplicity.blocks','Multiplicity.blocks_bound','Multiplicity.forty_two',
                     'Multiplicity.twelve_example', 'Allotment.labeled_count',
                     'Allotment.aligned_count','Allotment.repeated_count','Allotment.repeated_lower',
                     'Allotment.four_example','Allotment.six_example','Rays.certified','Rays.terminal',
                     'Rays.classify11','Rays.long','Rays.interior','Rays.five','Rays.finite_bound',
                     'Rays.exponential','Rays.typical','Rays.partition','Rays.density_one',
                     'Window.no_slide','Window.finite_first_gap','Window.no_bad','Window.preserve',
                     'Window.Descent.periods_screen',
                     'Window.Descent.periods_end',
                     'Window.Descent.signed_test',
                     'Window.Descent.final_check',
                     'Window.Descent.exclude',
                     'Window.Descent.common_one',
                     'Pieces.terminal_sets',
                     'Pieces.choices_step',
                     'Pieces.base_upper',
                     'Pieces.local_counts',
                     'Pieces.exact_terminals',
                     'Pieces.eight_excess','Pieces.nine_excess','Pieces.total_nine',
                     'Window.first_two_iff','Window.gap_alternative','Window.Head.completes_iff',
                     'Window.Head.Possible.fourth','Window.Descent.safe_eight',
                     'Window.Descent.final_eight','Pieces.threshold','Pieces.along_three',
                     'Pieces.sharp_limit','Pieces.slice_iff','Pieces.boundary_model',
                     'Pieces.Later.growth','Pieces.later_beyond_eight',
                     'Window.late_zero','Window.gap_through_27','Window.Head.FilterOdd.walk_sound',
                     'Window.Head.Thin.two_full','Pieces.choices_six','Pieces.thin_lists','Pieces.edge_six',
                     'Pieces.paired_lists','Pieces.nine_explicit','Pieces.paired_chart',
                     'Window.Head.Second.quadratic_gap','Window.Head.Second.two_long',
                     'Window.Head.Second.all_equal','Pieces.equal_four_lists','Pieces.equal_four_count',
                     'Pieces.WindowPoly.first_divisor','Pieces.WindowPoly.stable',
                     'Pieces.WindowPoly.jump_strict','Pieces.tower_power',
                     'Window.mixed_form','Window.times_seven','Window.forty_two_exact',
                     'Window.forty_nine_exact','Window.all_lengths','Window.sets48','Window.sets56',
                     'Window.forty_eight_exact','Window.fifty_six_exact','Window.mixed_lengths',
                     *[f'Rays.covers{n}' for n in range(5,12)]]:
            self.assertIn("'WordBases."+name+"' depends on axioms:",log)



class ShiftChecks(unittest.TestCase):
    @staticmethod
    def text(name):
        return (v.ROOT/name).read_text(encoding='utf-8-sig')

    def data(self,key):
        return json.loads(self.text('evidence/shift-'+key+'.json'))

    def records(self,key):
        import csv
        return list(csv.DictReader(self.text('evidence/shift-'+key+'.csv').splitlines()))

    def test_shift_formal_scope(self):
        src=self.text('lean/Audit.lean').splitlines()
        log=self.text('evidence/replay.log')
        p='WordBases.Pieces.WindowPoly.Path.Shift.'
        names=[s[7:] for s in src if s.startswith('#check '+p)]
        self.assertEqual(len(names),2546)
        prior=[n for n in names if not n.startswith(p+'Collision.Spacing.Dilute.')]
        self.assertEqual(len(prior),1114)
        self.assertEqual(sum(not n.startswith(p+'Collision.Spacing.SparseEnds.') for n in prior),886)
        self.assertEqual(len(set(names)),len(names))
        self.assertIn('public import WordBases.ShiftThreshold',self.text('lean/WordBases.lean'))
        for short in ('window','arrival_iff','first_list','first_count','count','single_all','single_one',
                      'Double.all_offsets','Double.count','Triple.hit_iff','Triple.first_words','Triple.total',
                      'frame_key','lower_bound','six_family','sixteen','squares','example_65',
                      'RangeFamily.common_width','RangeFamily.threshold','RangeFamily.unbounded',
                      'RangeFamily.simultaneously'):
            name=p+short
            self.assertIn(name,names)
            self.assertEqual(src.count('#print axioms '+name),1)
            self.assertIn("'"+name+"' depends on axioms:",log)
        self.assertIn('OK  5332 named theorems: 4718 public, 614 private.',log)

    def test_shift_paper_matrices(self):
        import shift_raw as r
        page=self.text('notes/first-arrivals.tex').split('From the score back to the words}',1)[1].split(r'\pp',1)[0]
        values=[31,59,62,111,123,125]
        self.assertEqual([int(w,2) for w in re.findall(r'\\fref{([01]+)}',page)],values)
        grids=[[[int(x) for x in line.strip().split('&')] for line in grid.split(r'\\')]
               for grid in re.findall(r'\\bmat{([^}]+)}',page)]
        self.assertEqual(len(grids),2)
        self.assertEqual(grids[0],[v.blocks(w,7)[1:] for w in values])
        self.assertEqual(grids[1],r.border(9,2,(1,2,4,5,7,9),(2,3,5,7,8)))
        self.assertEqual([v.det(t) for t in grids],[1,-1])
        self.assertEqual([int(s['units']) for s in self.records('raw')
                         if s['N']=='9' and s['H']=='5'],[1155,1155,1156,1156])
        for name in ('first-arrivals','arrival-density'):
            tex=self.text('notes/'+name+'.tex')
            self.assertIn(r'pdfauthor={}',tex)
            self.assertIn(r'\head{AI assistance.}',tex.split(r'\pp')[-1])
            self.assertIn(r'\end{document}',tex)

    def test_shift_signed_paper_table(self):
        from math import comb
        tex=self.text('notes/first-arrivals.tex')
        rows=re.findall(r'^(\d+(?: & \d+){7})\\\\$',tex,re.M)
        self.assertEqual(len(rows),8)
        totals={}
        for row in rows:
            k=list(map(int,row.split(' & ')))
            totals.update(zip(k[::2],k[1::2]))
        self.assertEqual(sorted(totals),list(range(1,33)))
        cells=self.records('counts')
        self.assertEqual(len(cells),528)
        actual=dict.fromkeys(totals,0)
        keys=0
        for cell in cells:
            n,h,q,a,b,arr=map(int,cell.values())
            self.assertEqual(q,n-h)
            self.assertEqual(a+b,arr)
            self.assertTrue(min(a,b)>=0)
            actual[n]+=arr
            keys+=comb(n+h,2*h)
            if h<=3:
                self.assertEqual((a,b),(int((n,h)==(6,3)),0))
        self.assertEqual(actual,totals)
        self.assertEqual((sum(totals.values()),keys),(75505,27777890035255))

    def test_shift_raw_catalogue(self):
        from math import comb
        import shift_raw as r
        rows=self.records('raw')
        self.assertEqual(len(rows),274)
        self.assertEqual(sum(int(x['sets']) for x in rows),4184818)
        self.assertEqual([(int(x['N']),int(x['H']),int(x['offset'])) for x in rows],
                         [(n,h,m) for n in range(1,11) for h in range(1,n+1)
                          for m in range(min(5,12-n)+1)])
        units={}
        new=[]
        for x in rows:
            n,h,q,m,num,nz,u,a=map(int,x.values())
            self.assertEqual(num,comb(n+m-1,q)*comb(n+m,h))
            self.assertTrue(num>=nz>=u>=a>=0)
            self.assertEqual(u,units[n,h,m-1]+a if m else r.initial(n,h))
            units[n,h,m]=u
            new.extend([(n,h,m)]*a)
        cert=self.data('raw')
        self.assertEqual(len(cert),6)
        self.assertEqual(new,[(w['n'],w['h'],w['m']) for w in cert])
        for w in cert:
            n,m=w['n'],w['m']
            e,y,t=(tuple(w[i]) for i in ('light','heavy','cuts'))
            self.assertEqual(sorted(e+t),list(range(1,n+m)))
            self.assertEqual(r.words(n,m,e,y),tuple(w['words']))
            self.assertEqual(abs(v.det([v.blocks(z,n+m)[m:] for z in w['words']])),1)
            self.assertEqual(abs(v.det(r.border(n,m,t,y))),1)
            self.assertTrue(any(v.word(z).endswith('0') for z in w['words']))

    def test_shift_certificates(self):
        from math import comb
        report=self.data('certificate')
        self.assertEqual(report['early']['by_width'],[comb(n+3,6) for n in range(3,16)])
        self.assertEqual(sum(report['early']['by_width']),50388)
        self.assertEqual(report['early']['wins'],[[6,[2,3,5],[3,5,6],-1,[1,4,6],[31,59,62,111,123,125]]])
        self.assertEqual(report['medium'],{'survivors':112,'total':sum(comb(n//2+1,3) for n in range(16,128))})
        cert=self.records('fences')
        self.assertEqual(len(cert),43)
        for start,stop in ((128,127),(256,639),(1280,639)):
            covered=[]
            for r in cert:
                if int(r['row_min'])==start:
                    L,U,z,m=map(int,(r['L'],r['U'],r['z'],r['m']))
                    self.assertEqual(m,max(start,2*L))
                    self.assertTrue(1<=z<=L<=U<=2*z)
                    self.assertGreater(comb(m,L),(m+2)*comb(m,z-1))
                    covered.extend(range(L,U+1))
            self.assertEqual(covered,list(range(3,stop+1)))

    def test_shift_mirror_rank(self):
        from math import comb
        import shift
        m=self.data('certificate')['mirror']
        self.assertEqual(m['constructed'],9*comb(19,9))
        self.assertEqual(len(m['raw_examples']),3)
        for example in m['raw_examples']:
            marks=tuple(example['marks'])
            u=example['u']
            n,t,y=shift.build(1,11,u,marks)
            self.assertEqual((n,list(t),list(y)),(65,example['cuts'],example['heavy']))
            self.assertEqual(shift.score(n,t,y),-1)
            rank=0
            for i,(a,b) in enumerate(zip((0,)+marks,marks)):
                rank+=sum(comb(19-j,8-i) for j in range(a+1,b))
            self.assertEqual(9*rank+u+1,example['ordinal'])

    def test_shift_common_width(self):
        import shift_threshold as z
        import shift_raw as r
        obj=self.data('threshold')
        self.assertEqual(obj['common_width'],2309)
        self.assertEqual(obj['four'],[[list(v) for v in z.four(2309,b)] for b in (6,10)])
        self.assertEqual(sum(sum(row['counts'].values()) for row in obj['complete_mark_ranges']),663609)
        for row in obj['complete_mark_ranges']:
            s=row['s']
            self.assertEqual(row['counts'],{str(h):z.total(s,h) for h in range(5,6*s+6)})
        for s in (1,2,3,4,7,27):
            n=84*s+41
            for h in range(5,6*s+6):
                self.assertGreaterEqual(z.total(s,h),s//2+1)
                u=s if h==5 else s//2
                marks=tuple(range(1,h-4-h%2)) if h>5 else ()
                t,y=z.more(s,u,s if h%2 else None,marks)
                self.assertEqual((len(t),r.score(n,t,y)),(h,-1))

    def test_shift_slack_and_defects(self):
        from math import comb
        import shift_counts as z
        for n in range(1,9):
            for h in range(1,n+1):
                codes=set()
                for t,y in z.chains(n,h):
                    code=z.coordinates(n,t,y)
                    self.assertEqual((sum(code),len(code)),(n-h,2*h+1))
                    self.assertEqual(z.recover(n,code),(t,y))
                    self.assertEqual(z.errors(n,t,y),z.score(n,t,y))
                    codes.add(code)
                self.assertEqual(len(codes),comb(n+h,2*h))

    def test_shift_negative_controls(self):
        import shift_raw as r
        import shift_threshold as z
        import shift_counts as c
        import shift
        self.assertEqual(r.score(6,(1,3,5),(3,5,6)),-64)
        self.assertFalse(r.interlaces((1,2,5),(3,5,6)))
        self.assertFalse(r.interlaces((2,3,6),(3,5,6)))
        for f,args in [(z.four,(40,6)),(z.four,(41,10)),(z.four,(83,6)),(z.more,(1,2,1,())),
                       (z.more,(1,1,2,())),(shift.build,(1,11,0,(1,1,3))),
                       (shift.build,(1,11,9,(1,))), (c.recover,(6,(0,)*7)),
                       (c.recover,(6,(-1,4,0,0,0,0,0))),(r.to_word,(3,5)),
                       (r.border,(6,1,(2,3),(3,5,6))),(z.test_key,(41,(4,6,35,41),(6,24,41,42)))]:
            with self.subTest(f=f.__name__,args=args),self.assertRaises(ValueError):
                f(*args)

    def test_shift_reader(self):
        html=self.text('shift.html')
        self.assertIn("default-src 'none'",html)
        for bad in ('<script src=','fetch(','<link rel="stylesheet"','eval('):
            self.assertNotIn(bad,html)
        counts=json.loads(html.split('const counts=',1)[1].split(';',1)[0])
        self.assertEqual(len(counts),33)
        for n,h,q,a,b,w in (map(int,row.values()) for row in self.records('counts')):
            self.assertEqual(counts[n][h],[a,b])
        data=self.data('browser')
        self.assertEqual((data['requests'],data['errors'],data['protocol']),([],[],'file:'))
        for k,v0 in dict(rawProfiles=77,rawSets=17838,rawWitnesses=6,directConstructions=4,
                        countRows=528,firstArrivals=75505,constructed=1569).items():
            self.assertEqual(data[k],v0)
        self.assertGreater(int(data['largeOrdinal']),2**53)


class RateChecks(unittest.TestCase):
    @staticmethod
    def text(name):
        return (v.ROOT/name).read_text(encoding='utf-8-sig')

    def data(self,key):
        return json.loads(self.text('evidence/'+key+'.json'))

    def rows(self,key):
        import csv
        return list(csv.DictReader(self.text('evidence/'+key+'.csv').splitlines()))

    def test_rates_formal_scope(self):
        src=self.text('lean/Audit.lean').splitlines()
        log=self.text('evidence/replay.log')
        p='WordBases.Pieces.WindowPoly.Path.Shift.'
        goals=[('Golden',58,'fibonacci diagonal large_height golden at_305 height_91'),
               ('Sparse',70,'no_arrivals inherited_only exact_count necessary_dyadic'),
               ('Collision',2182,'maximum maximum_value atom_le rational_mass difference_peak catalogue_count')]
        for ns,k,targets in goals:
            root=p+ns+'.'
            names=[s[7:] for s in src if s.startswith('#check '+root)]
            self.assertEqual((len(names),len(set(names))),(k,k))
            self.assertEqual(set(names),{s[len('#print axioms '):] for s in src if s.startswith('#print axioms '+root)})
            for x in targets.split():
                self.assertIn(root+x,names)
                self.assertRegex(log,"'"+re.escape(root+x)+r"' (depends on axioms|does not depend)")
        self.assertIn('OK  5332 named theorems: 4718 public, 614 private.',log)
        self.assertIn('WordBases: 4497 theorem roots',log)

    def test_golden_heights_independent(self):
        # Count arbitrary end cells, keeping the cost of their marks.
        def strip(n,strict):
            ways=[[0]*(n+1) for _ in range(n+1)]
            ways[0][0]=1
            for u in range(1,n+1):
                for w in range(1+strict,u+1):
                    for r in range(1,u-w+2):
                        ways[u][r]+=(w-strict)*ways[u-w][r-1]
            return ways[n]
        guess=[0]*306
        for i,a in enumerate(strip(18,1)):
            for j,b in enumerate(strip(83,0)):
                guess[2*(i+j)+7]+=a*b
        rows=self.rows('golden-heights')
        self.assertEqual([(int(r['N']),int(r['H']),int(r['q']),int(r['constructed'])) for r in rows],
                         [(305,h,305-h,guess[h]) for h in range(1,306)])
        self.assertEqual([i for i,t in enumerate(guess) if t],list(range(11,192,2)))
        w=self.data('golden-witnesses')
        self.assertEqual((guess[11],guess[191]),(1411,1))
        self.assertEqual((sum(guess),guess.index(max(guess)),max(guess)),(w['total'],w['peak'],w['lower']))
        src=self.text('lean/WordBases/GoldenLimit.lean')
        for x in [w['total'],w['lower']]:
            self.assertGreater(x,2**100)
            self.assertIn(str(x)+' ≤',src)

    def test_golden_witnesses_from_signed_pascal(self):
        from math import comb
        import golden as g
        data=self.data('golden-witnesses')['examples']
        direct=[]
        for s in data:
            t=tuple(s['cuts'])
            y=tuple(s['heavy'])
            q=(0,)+y[:-1]
            self.assertEqual((len(t),len(y),y[-1],t[-1]),(s['H'],s['H'],306,305))
            self.assertTrue(all(a<=x<b for a,x,b in zip(q,t,y)))
            self.assertGreater(t[0],0)
            terms=[(b-a)*(-1)**x*comb(305,x) for a,x,b in zip(q,t,y)]
            self.assertEqual((sum(terms[:-1]),terms[-1],s['score']),(0,-1,-1))
            self.assertEqual(g.key(0,s['H'],int(s['ordinal'])),g.invert(0,t,y))
            for x,u in [(33,34),(62,63),(245,246)]:
                self.assertEqual(terms[t.index(x)],-terms[t.index(u)])
            self.assertNotEqual(sum(terms)+comb(305,305),-1)
            if 'raw' in s:
                self.assertEqual((abs(s['raw']),abs(s['border'])),(1,1))
                direct.append(s['H'])
        self.assertEqual((len(data),direct),(7,[11,91,191]))

    def test_golden_rank_order_and_rejections(self):
        from itertools import combinations
        import golden as g
        for n in range(10):
            for k in range(n+1):
                for i,target in enumerate(combinations(range(n),k)):
                    self.assertEqual(g.unrank(n,k,i),target)
        for h,j in [(11,0),(11,-1),(11,1412),(12,1),(9,1),(191,2),(193,1),(307,1)]:
            with self.assertRaises(ValueError):g.key(0,h,j)
        for fn,args in [(g.params,(-1,)),(g.duo,(305,36,19)),(g.duo,(305,35,18)),
                        (g.marked,(18,(2,2,3))),(g.free_cells,(70,83,(0,83,83)))]:
            with self.assertRaises(ValueError):fn(*args)

    def test_golden_boundary_splits(self):
        import golden as g
        for h in range(11,192,2):
            j=0
            for m,d,a,b in g.splits(0,h):
                left,right=2*m+1,2*d+1
                self.assertEqual(g.key(0,h,j+1),(tuple(range(left)),tuple(range(right))))
                j+=a*b
                self.assertEqual(g.key(0,h,j),(tuple(range(17-left,17)),tuple(range(83+d-right,83+d))))
            self.assertEqual(g.count(0,h),j)

    def test_sparse_integer_cutoff(self):
        records=self.rows('sparse-bits')
        self.assertEqual(len(records),8)
        for q,row in enumerate(records):
            b=2*q+3
            k=2*(b+1)
            for _ in range(b):
                a=(8*b+4)*k**2
                k=a*(a.bit_length()+1)
            n=max(k,2*b*(b+1))
            d=((n-1).bit_length()-1).bit_length()-1
            upper=b+(4*(b.bit_length()-1)+24).bit_length()-1
            self.assertEqual(list(map(int,row.values())),[q,b,b,n.bit_length(),d,upper])
            self.assertLessEqual(d,upper)

    def test_sparse_bands_strict(self):
        import sparse as s
        rows=self.rows('sparse-bands')
        self.assertEqual(len(rows),15)
        vals=[]
        for row in rows:
            i=row['type']
            vals.append((int(i) if i.isnumeric() else i,int(row['right_10000']),int(row['beta_10000'])))
        self.assertEqual(s.band_check(vals),self.text('evidence/sparse-bands.csv'))
        for bad in [vals[1:],vals[:-1],[(108,90,10551)]+vals[1:],vals[:-2]+[('D',3334,22857),vals[-1]]]:
            with self.assertRaises(ValueError):s.band_check(bad)

    def test_sparse_tags_roundtrip(self):
        import sparse as s
        cells=((0,5,6),(6,6,7),(7,10,11),(11,12,14))
        marks,out=s.clipped(cells,1)
        self.assertEqual(marks,((0,5),(7,10)))
        self.assertEqual(s.unclip(marks,out,1),cells)
        with self.assertRaises(ValueError):s.unclip(((0,4),(7,10)),out,1)
        self.assertEqual(s.clipped(cells,6),((),cells))

    def test_cutoff_padded_partial_tail(self):
        import concentration as c
        # The N=6 arrival has last endpoint 6, strictly less than N+1.
        t,y=(2,3,5),(3,5,6)
        self.assertEqual(c.score(6,t,y),-1)
        for width in [1,2,3,4,7]:
            z=c.pad(6,width,t,y)
            self.assertEqual(c.unpad(6,width,z),((0,2,3),(3,3,5),(5,5,6)))
            self.assertEqual(z[2][-1][2],7)
            with self.assertRaises(ValueError):c.unpad(6,width,(6,z[1],z[2][:-1]))
        self.assertEqual(c.seams(9,5),[0,5,10])
        self.assertEqual(c.seams(8,2),[0,2,4,5,7,9])

    def test_folded_fibers_by_compositions(self):
        # Generate length compositions by separators and take the Cartesian
        # product of the admissible cut positions in every interval.
        from itertools import product
        from collections import Counter
        rows=self.rows('concentration-fibers')
        self.assertEqual(len(rows),8)
        for n,row in enumerate(rows):
            digits=[]
            for mask in range(1<<max(0,n-1)):
                edges=[0]+[i for i in range(1,n) if mask&(1<<(i-1))]+([n] if n else [])
                spans=list(zip(edges,edges[1:]))
                for ts in product(*(range(a,b) for a,b in spans)):
                    d=[0]*n
                    for t,(a,b) in zip(ts,spans):d[t]=b-a
                    digits.append(tuple(d))
            hist=Counter(tuple(a+b for a,b in zip(x,y)) for x in digits for y in digits)
            J=(2**(n+1)+(-1)**n)//3
            self.assertEqual([u for u,k in hist.items() if k>=J],[(2,)*n])
            self.assertEqual(list(map(int,row.values())),[n,len(digits),len(digits)**2,len(hist),J,1])

    def test_folded_weights_by_coefficient(self):
        from math import comb
        from fractions import Fraction
        records=self.rows('concentration-blocks')
        self.assertEqual(len(records),30)
        for row in records:
            n=int(row['length'])
            z=Fraction(row['tilt'])
            def partition(y):
                return sum(comb(n+h-1,2*h-1)*y**h for h in range(1,n+1))
            self.assertEqual(int(row['strips']),partition(1))
            self.assertEqual(Fraction(row['total_weight']),partition(z)**2)
            self.assertEqual(Fraction(row['bound']),partition(z*z))
            if int(row['sign'])==-1:
                self.assertEqual(row['max_weight'],row['bound'])
            else:self.assertLessEqual(Fraction(row['max_weight']),partition(z*z))

    def test_rates_reader(self):
        a=self.data('golden-browser')
        self.assertEqual((a['requests'],a['errors'],a['protocol']),([],[],'file:'))
        self.assertEqual((a['smallKeys'],a['localPairs'],a['heightRows'],a['weights'],a['cutoffs']),(1411,332810,305,41,8))
        self.assertEqual(int(a['total']),self.data('golden-witnesses')['total'])
        self.assertEqual(int(a['peak']),self.data('golden-witnesses')['lower'])
        self.assertGreaterEqual(len(a['viewports']),8)
        html=self.text('golden.html')
        self.assertIn("default-src 'none'",html)
        self.assertNotRegex(html,r'<script src=|fetch\(|<link rel="stylesheet"|eval\(')
        self.assertIn('y_H\\le N+1',self.text('notes/golden.md'))


class MomentChecks(unittest.TestCase):
    @staticmethod
    def text(name):
        return (v.ROOT/name).read_text(encoding='utf-8-sig')

    def rows(self, name):
        import csv
        return list(csv.DictReader(self.text('evidence/'+name+'.csv').splitlines()))

    def test_marked_formal_scope(self):
        root='WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment.'
        src=self.text('lean/Audit.lean').splitlines()
        log=self.text('evidence/replay.log')
        names=[s[7:] for s in src if s.startswith('#check '+root)]
        self.assertEqual(len(names),96)
        self.assertEqual(set(names),{s[len('#print axioms '):] for s in src
                                     if s.startswith('#print axioms '+root)})
        for n in ['fiber_eq','marked_peak','pick_maximum','maximum','peak_value',
                  'rec_peak','third_order','tilt_below','mix_sharp','ties']:
            self.assertIn(root+n,names)
            self.assertRegex(log,"'"+re.escape(root+n)+r"' (depends on axioms|does not depend)")
        self.assertIn('0<b',self.text('lean/WordBases/FoldMomentTilt.lean'))
        self.assertIn('b≤a',self.text('lean/WordBases/FoldMomentTilt.lean'))

    def test_marked_direct_dimer_counts(self):
        from math import comb
        for n,r in enumerate(self.rows('marked-moments')):
            def coeff(k,base):
                return sum(comb(n-j,j)*2**j*comb(n-2*j+base,k) for j in range(n//2+1))
            for key,b in [('common',0),('total',n)]:
                self.assertEqual(list(map(int,r[key+'_max'].split())),[coeff(k,b) for k in range(n+b+1)])
                self.assertEqual(list(map(int,r[key+'_ties'].split())),
                                 [3 if (n,b,k)==(2,0,1) else 1 for k in range(n+b+1)])

    def test_marked_three_and_empty(self):
        import marked as m
        self.assertEqual(m.census(0),(1,{():{0:1}}))
        _,d=m.census(3)
        self.assertEqual(d[(3,0,3)],{2:2,4:2})
        self.assertEqual(d[(2,2,2)],{4:4,6:1})
        for a,b in [(4,5),(6,7),(1,1),(3,2),(855,1000),(856,1000)]:
            diff=m.scaled(d[(2,2,2)],3,a,b)-m.scaled(d[(3,0,3)],3,a,b)
            self.assertEqual(diff,a*a*(a**4+2*a*a*b*b-2*b**4))
            self.assertEqual(diff<0,(a,b) in [(4,5),(855,1000)])

    def test_marked_reject_bad_table(self):
        import marked as m
        s=self.text('evidence/marked-moments.csv')
        for bad in [s.replace('length','width'),s.replace('0,1,1,1,','0,1,1,'),
                    '\n'.join(s.splitlines()[:-1])]:
            with self.assertRaises(ValueError):m.parse(bad)
        with self.assertRaises(ValueError):
            m.verify(m.parse(s.replace('32800','32801')))

    def test_marked_sign_certificate(self):
        import marked_threshold as m
        s=self.text('evidence/marked-threshold.csv')
        self.assertEqual(m.as_csv(m.certificate()).decode('ascii'),s)
        count=0
        for r in self.rows('marked-threshold'):
            a=list(map(int,r['difference_low_first'].split()))
            b=r['shifted_low_first']
            if b.startswith('z^3'):
                self.assertEqual(a,[0,0,0,-2,0,2,0,1])
                continue
            count+=1
            c=list(map(int,b.split()))
            self.assertEqual(len(c),len(a))
            self.assertGreater(c[0],0)
            self.assertGreaterEqual(min(c),0)
            # Independent polynomial identity by evaluation at degree+1 inputs.
            for x in range(len(a)):
                self.assertEqual(sum(v*x**i for i,v in enumerate(c)),
                                 sum(v*(x+17)**i*20**(len(a)-1-i) for i,v in enumerate(a)))
        self.assertEqual(count,63)
        for p in [{},{0:-1},{0:4,1:-1},{4:1,2:2,0:-2}]:
            with self.assertRaises(ValueError):m.positive(p)

    def test_marked_state_totals(self):
        rows=self.rows('marked-active')
        self.assertEqual([sum(int(r[x]) for r in rows) for x in ('states','ordered_pairs','targets',
                         'extra_at_root','one_lag_at_root')],[360,484136,220509,1,1])
        for r in rows:
            n=int(r['length'])
            self.assertEqual(int(r['states']),
                             {'aligned':1,'one':2*n+1,'both':(2*n+1)*(2*n+2)}[r['lags']])
            if int(r['extra_at_root']):
                self.assertEqual((n,r['lags']),(3,'aligned'))

    def test_marked_lag_clipping(self):
        import marked_threshold as m
        for n in range(1,5):
            def partitions(u,v):
                rows=m.active(n,0)
                def digit(d,x,j):
                    return d[j]+(x if d[j] and not any(d[:j]) else 0)
                by_target={}
                for i,(a,h) in enumerate(rows):
                    for j,(b,l) in enumerate(rows):
                        w=tuple(digit(a,u,t)+digit(b,v,t) for t in range(n))
                        by_target.setdefault(w,[]).append((i,j))
                return sorted(map(tuple,by_target.values()))
            for u,v in [(200,190),(100,99),(100,2),(100,100),(40,0),(3,1)]:
                b=min(v,2*n+1)
                self.assertEqual(partitions(u,v),partitions(b+min(u-v,2*n+1),b))

    def test_spacing_boundary_conditions(self):
        import spacing as s
        self.assertEqual(s.transfer((),False),{0:1})
        for w in [(0,),(3,),(1,1,1),(0,0,0),(0,3,3,1,0),(7,1,0,0)]:
            self.assertFalse(s.transfer(w))
        self.assertEqual(s.transfer((6,0,2,0)),{3:2})
        self.assertEqual(s.transfer((3,0,3)),{2:2,4:2})
        self.assertEqual(s.transfer((3,0,3),True),{4:2})
        self.assertEqual(s.transfer((3,0,4,0,3)),{4:4,6:4})
        self.assertEqual(s.transfer((3,0,4,0,3),True),{6:4})

    def test_spacing_periodic_recurrence(self):
        import spacing as s
        for k in [1,2,3,5,9,17]:
            for z in [1,2,5]:
                t=z*z
                a,b=1,k*t
                for m in range(7):
                    h=s.transfer(s.target(k,m),True)
                    self.assertEqual(sum(n*z**d for d,n in h.items()),k*t*t*a)
                    a,b=b,t*(k*b+2*a)

    def test_spacing_isolated_roots(self):
        from fractions import Fraction
        for r in self.rows('spacing-rates'):
            a,b,k,lo,hi=map(int,r.values())
            self.assertEqual(hi-lo,1)
            t=Fraction(a,b)**2
            def score(x,j):
                u=Fraction(x,10**12)**j
                return u*u-t*(j*u+2)
            self.assertLessEqual(score(lo,k),0)
            self.assertGreater(score(hi,k),0)
            for j in set([1,k//2,k-1,k+1,k+2,2*k])-{0,k}:
                self.assertGreater(score(lo,j),0)

    def test_spacing_crossing_order(self):
        from fractions import Fraction
        rows=self.rows('spacing-crossings')
        self.assertEqual(len(rows),32)
        previous=10**12
        for j,r in enumerate(rows,1):
            k,l,a,b,lo,hi=map(int,r.values())
            self.assertEqual((k,l,b-a,hi-lo),(j,j+1,1,1))
            self.assertLess(b,previous)
            previous=a
            def sign(p):
                x=Fraction(p,10**12)
                return (l-k*x)*x**l-2*(x*x-1)
            self.assertGreater(sign(lo),0)
            self.assertLess(sign(hi),0)
        self.assertEqual(int(rows[0]['weight_lower']),697814180685)

    def test_spacing_translated_entries(self):
        import spacing as s
        for w in range(1,16):
            for left in [-99,-1,0,1,w//2,w-1,w,w+1,95]:
                s.block(w,left)

    def test_spacing_stability_geometry(self):
        # For two adjacent optimal spacings, neighboring regular sites
        # cannot use different spacings. Check the counting of uncovered sites.
        import marked as m
        for n in range(1,7):
            for w in m.census(n)[1]:
                for opts in [{1},{1,2},{2,3},{3,4}]:
                    W=bad=covered=extra=0
                    prev=None
                    for i,x in enumerate(w):
                        if not x:continue
                        L=2*i-W+1
                        W+=x
                        if 2*L==x and L in opts:
                            if prev is None:
                                covered+=1
                                extra+=L-1
                            else:
                                self.assertEqual((prev[1],i-prev[0]),(L,L))
                                covered+=L
                            prev=(i,L)
                        else:
                            bad+=x
                            prev=None
                    self.assertEqual(2*(n-covered),bad+2*extra)

    def test_marked_browser(self):
        r=json.loads(self.text('evidence/marked-browser.json'))
        self.assertEqual((r['protocol'],r['requests'],r['errors']),('file:',[],[]))
        self.assertEqual((r['weights'],r['distinctSpacings'],r['brackets']),(1901,162,16))
        self.assertEqual((r['orderedPairs'],r['targets']),(24276,4873))
        self.assertGreaterEqual(len(r['viewports']),10)
        html=self.text('marked.html')
        self.assertIn("default-src 'none'",html)
        self.assertNotRegex(html,r'<script src=|fetch\(|<link rel="stylesheet"|eval\(')

    def test_marked_review_drafts(self):
        for name in ['marked-cuts','spacing-rates']:
            tex=self.text('notes/'+name+'.tex')
            self.assertIn(r'pdfauthor={}',tex)
            self.assertIn('AI assistance.',tex)
            self.assertIn('ANONYMOUS REVIEW DRAFT',tex)
            self.assertTrue((v.ROOT/('output/pdf/'+name+'.pdf')).read_bytes().startswith(b'%PDF-'))

class SpacingProofs(unittest.TestCase):
    @staticmethod
    def read(name):
        return (v.ROOT/name).read_text(encoding='utf-8-sig')

    def test_real_scope(self):
        ns='WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.'
        src=self.read('lean/Audit.lean').splitlines()
        log=self.read('evidence/replay.log')
        checks=[s[7:] for s in src if s.startswith('#check '+ns)]
        reports=[s[14:] for s in src if s.startswith('#print axioms '+ns)]
        self.assertEqual(checks,reports)
        self.assertEqual((len(checks),len(set(checks))),(1997,1997))
        checks=[n for n in checks if not n.startswith(ns+'Dilute.')]
        self.assertEqual(len(checks),565)
        tilt=[n for n in checks if not n.startswith(ns+'SparseEnds.')]
        self.assertEqual(len(tilt),337)
        earlier=[n for n in tilt if not n.startswith(ns+'FiniteTilt.')]
        self.assertEqual(len(earlier),192)
        self.assertEqual(len(list((v.ROOT/'lean/WordBases').glob('FoldSpace*.lean'))),42)
        for t in ('exact_fiber','one_inequality','attain','unique_high','phase','two_sided',
                  'spacing_formula','threshold_limit','nth_root_limit','exactly_two','first_value',
                  'first_switch','table_rates','switch_ranges','half','finite_winner','maximizer'):
            self.assertIn(ns+t,checks)
        for name in checks:
            self.assertIn("'"+name+"' ",log)
        self.assertIn('public import WordBases.FoldSpaceTables',self.read('lean/WordBases.lean'))

    def test_real_limit_statement(self):
        s=self.read('lean/WordBases/FoldSpaceLimit.lean')
        self.assertIn('∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ',s)
        self.assertIn('|root n (peak z n) - rho z| < ε',s)
        self.assertIn('∀ k : ℕ, 0<k → base z k ≤ rho z',s)
        self.assertIn('theorem two_sided (hz : 0<z)',s)
        self.assertIn('∃ k : ℕ, 0<k ∧ base z k=rho z',s)
        self.assertIn('∑ p ∈ fiber v, z^(p.1.length+p.2.length)',self.read('lean/WordBases/FoldSpacePaths.lean'))

    def test_pivot_search(self):
        import spacing_certificates as sc
        for q in range(1,90):
            for p in range(q+1,3*q+1):
                expected=next(j for j in range(1,q+1) if sc.crossing_sign(p,q,j)>=0)
                self.assertEqual(sc.pivot(p,q),expected)
                self.assertLessEqual(expected,(p-1)//(p-q))

    def test_fraction_trial(self):
        from fractions import Fraction as F
        from spacing_certificates import trial
        self.assertEqual(trial(F(1),F(2)),(1,0))
        self.assertEqual(trial(F(1,2),F(11,10)),(9,-1))
        self.assertEqual(trial(F(4,5),F(3,2)),(1,1))
        self.assertEqual(trial(F(1,10),F(1003695641867,10**12)),(270,-1))
        self.assertEqual(trial(F(1,10),F(1003695641868,10**12)),(270,1))
        self.assertEqual(trial(F(1,100),F(1)),(None,-1))

    def test_pivot_invalid_inputs(self):
        import spacing_certificates as sc
        from fractions import Fraction as F
        for p,q in ((1,1),(4,0),(3,4),(-1,-3)):
            self.assertRaises(ValueError,sc.pivot,p,q)
            self.assertRaises(ValueError,sc.crossing_sign,p,q,5)
        self.assertRaises(ValueError,sc.crossing_sign,7,6,0)
        for a,b in [(0,1),(1,0),(-1,2),(2,-1)]:
            self.assertRaises(ValueError,sc.trial,F(a),F(b))

    def test_pivot_vs_direct(self):
        from fractions import Fraction as F
        import spacing_certificates as sc
        for z in (F(1,5),F(1,2),F(4,5),F(1),F(6,5),F(2)):
            for p in range(51,301):
                b=F(p,50)
                k,sgn=sc.trial(z,b)
                ds=[sc.polynomial(z.numerator,z.denominator,j,p,50) for j in range(1,65)]
                self.assertEqual(sgn,(min(ds)>0)-(min(ds)<0))
                self.assertLessEqual(k,50)

    def test_polynomial_identities(self):
        from fractions import Fraction as F
        from spacing_certificates import crossing_sign
        for b in (F(1001,1000),F(11,10),F(5,4),F(2),F(25,7)):
            q=lambda j:F(crossing_sign(b.numerator,b.denominator,j),b.denominator**(j+2))
            self.assertEqual(q(1),b**3-2)
            for k in range(1,33):
                self.assertEqual(q(k+1)-q(k),(k+1)*(b-1)**2*b**(k+1))
                for t in (F(1,100),F(1,4),F(9,4)):
                    r=lambda j:b**(2*j)-t*(j*b**j+2)
                    self.assertEqual(r(k+1),b*b*r(k)+t*q(k))

    def test_lean_rate_rows(self):
        import spacing_certificates as sc
        s=sc.csv_rows('rates','a,b,gap,rate_lower,rate_upper')
        q=sc.lean_rows('Samples','samples',5)
        sc.verify_rates(s,q)
        self.assertEqual(s,q)
        self.assertEqual(q[6],(1,2,8,1105121496558,1105121496559))
        self.assertEqual(q[17],(1,1,1,2000000000000,2000000000001))

    def test_lean_switch_rows(self):
        import spacing_certificates as sc
        s=sc.csv_rows('crossings','gap,next,weight_lower,weight_upper,rate_lower,rate_upper')
        q=sc.lean_rows('Tables','switches',7)
        sc.verify_switches(s,q)
        p=q[0][-1]
        self.assertLess(p**3,2*sc.FINE**3)
        self.assertGreater((p+1)**3,2*sc.FINE**3)
        self.assertEqual(q[0][2:4],(697814180685,697814180686))
        self.assertEqual([r[0] for r in q],list(range(1,33)))

    def test_detect_changed_witness(self):
        import spacing_certificates as sc
        rows=sc.lean_rows('Tables','switches',7)
        public=[row[:6] for row in rows]
        for i,row in enumerate(rows):
            for delta in (-1,1):
                alt=list(rows)
                alt[i]=row[:-1]+(row[-1]+delta,)
                self.assertRaises(ValueError,sc.verify_switches,public,alt)
        self.assertRaises(ValueError,sc.verify_switches,public[:-1],rows[:-1])

    def test_detect_changed_rate(self):
        import spacing_certificates as sc
        rows=sc.lean_rows('Samples','samples',5)
        for i,(a,b,k,p,q) in enumerate(rows):
            for bad in [(a,b,k,p+1,q+1),(a,b,k,p-1,q-1),(a,b,k+1,p,q)]:
                alt=list(rows)
                alt[i]=bad
                self.assertRaises(ValueError,sc.verify_rates,alt,rows)
                self.assertRaises(ValueError,sc.verify_rates,alt,alt)
        self.assertRaises(ValueError,sc.verify_rates,rows[:-1],rows[:-1])

    def test_append_subfamily(self):
        from collections import Counter
        import spacing
        for x in [(),(2,),(3,0,3),(2,2),(1,3),(4,0,0,4),(0,)]:
            for y in [(),(2,),(3,1),(0,4),(1,1)]:
                want=Counter()
                for i,a in spacing.transfer(x).items():
                    for j,b in spacing.transfer(y).items():
                        want[i+j]+=a*b
                self.assertFalse(want-spacing.transfer(x+y))

    def test_padding_all_lengths(self):
        import spacing as s
        for k in (1,2,3,5,9,11):
            for n in range(41):
                if n<=k:
                    self.assertGreaterEqual(s.transfer((2,)*n)[2*n],1)
                    continue
                m,r=divmod(n-k-1,k)
                v=s.target(k,m)+(2,)*r
                self.assertEqual((len(v),sum(v)),(n,2*n))
                got=s.transfer(v)
                for degree,count in s.lower(k,m).items():
                    self.assertGreaterEqual(got[degree+2*r],count)

    def test_trial_browser(self):
        ui=json.loads(self.read('evidence/marked-browser.json'))
        self.assertEqual(ui['trials'],2*ui['weights'])
        self.assertEqual(ui['links'],14)
        self.assertIn('id="trialDemo"',self.read('marked.html'))
        self.assertIn('FoldSpacePivot.lean',self.read('marked.html'))

class FiniteTiltProofs(unittest.TestCase):
    @staticmethod
    def read(name):
        return (v.ROOT/name).read_text(encoding="utf-8-sig")

    def test_critical_endpoints(self):
        from finite_tilt import classify
        lo = 855599677167352
        self.assertEqual(classify(lo, 10**15)[0], 'bounded')
        self.assertEqual(classify(lo+1, 10**15)[0], 'exact')
        text = self.read('lean/WordBases/FoldPeakCritical.lean')
        for j in (lo, lo+1):
            self.assertIn(f'{j} / (10:ℝ)^15', text)

    def test_growth_endpoints(self):
        from finite_tilt import classify
        lo = 697814180685
        self.assertEqual(classify(lo, 10**12), ('growing', None))
        self.assertEqual(classify(lo+1, 10**12)[0], 'bounded')
        self.assertEqual(classify(1, 2), ('growing', None))
        self.assertEqual(classify(1, 1), ('exact', 10**6))

    def test_bad_weight(self):
        from finite_tilt import classify
        for a,b in ((1,0), (0,1), (1,-4), (-1,3), (-1,-1), (True,2), (3,1.5)):
            with self.assertRaisesRegex(ValueError, 'positive fraction'):
                classify(a,b)

    def test_ceiling_is_least(self):
        from finite_tilt import classify, SCALE
        for a in range(698, 856):
            name, u = classify(a, 1000)
            self.assertEqual(name,'bounded')
            self.assertEqual(classify(a*7, 7000), (name, u))
            self.assertLess((u-1)*(u-1-SCALE)*a*a, 2*10**6*SCALE**2)
            self.assertGreaterEqual(u*(u-SCALE)*a*a, 2*10**6*SCALE**2)

    def test_strict_polynomial_check(self):
        from finite_tilt import positive
        # x(1-x)^2 is positive on the open interval, vanishing at each end.
        self.assertTrue(positive((0,1,-2,1), True))
        self.assertFalse(positive((0,1,-3,1), True))
        for flag in (True,False):
            self.assertFalse(positive((0,0), flag))
        self.assertTrue(positive((-16,20), False))
        self.assertFalse(positive((-17,20), False))

    def test_recurrence_coefficients(self):
        from finite_tilt import coefficients
        from marked_threshold import peak
        for n in range(36):
            self.assertEqual(coefficients(n), peak(n))

    def test_forged_maxima(self):
        from finite_tilt import check_fibers, census
        _, rows = census(3)
        self.assertEqual(check_fibers(3, rows),24)
        for target, hist, error in [
                ((2,2,2),{4:5,6:1},'all twos'),
                ((3,0,3),{2:2,4:3},'303 coefficients'),
                ((3,3,0),{2:2,4:2},'all-twos comparison'),
                ((3,3,0),{2:3},'competitor comparison'),
                ((3,3,0),{1:1},'support')]:
            with self.assertRaisesRegex(ValueError, error):
                check_fibers(3, dict(rows) | {target:hist})

    def test_unique_on_both_sides(self):
        from finite_tilt import census, maximum
        _, table = census(3)
        lo = 855599677167352
        for a,b,v0 in [(lo,10**15,(3,0,3)),(lo+1,10**15,(2,2,2)),
                       (1,10**12,(3,0,3)),(10**10,7,(2,2,2))]:
            self.assertEqual(maximum(table,3,a,b)[1],[v0])

    def test_four_fifths(self):
        from fractions import Fraction
        from finite_tilt import census, maximum, polynomial
        for n in range(1,7):
            _, table = census(n)
            mass, names = maximum(table,n,4,5)
            self.assertEqual(names,[(3,0,3)] if n==3 else [(2,)*n])
            self.assertEqual(Fraction(mass,polynomial(n,4,5)), Fraction(1025,928) if n==3 else 1)

    def test_finite_transcript(self):
        import io
        from contextlib import redirect_stdout
        from finite_tilt import verify
        out = io.StringIO()
        with redirect_stdout(out):
            verify()
        self.assertEqual(out.getvalue(), self.read('evidence/finite-tilt.log'))

    def test_loss_reader(self):
        ui=json.loads(self.read('evidence/marked-browser.json'))
        self.assertEqual(ui['bands'],{'growing':598,'bounded':158,'exact':1145})
        self.assertEqual(ui['ratios'],6*ui['weights'])
        self.assertEqual(sum(ui['bands'].values()),ui['weights'])
        page=self.read('marked.html')
        self.assertEqual(re.findall(r'data-length="(\d+)"',page),list('123456'))
        for name in ['Threshold','Comparison','ThreePeak']:
            self.assertIn(f'FoldPeak{name}.lean',page)

    def test_audit_additions(self):
        audit=self.read('lean/Audit.lean')
        prefix='WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt.'
        paths=sorted((v.ROOT/'lean/WordBases').glob('FoldPeak*.lean'))
        self.assertEqual(len(paths),31)
        names=set()
        for path in paths:
            source=path.read_text('utf-8')
            self.assertIn('namespace '+prefix[:-1],source)
            names.update(prefix+n for n in re.findall(r'^theorem +(\S+)',source,re.M))
        self.assertEqual(len(names),145)
        for tag in ['#check ', '#print axioms ']:
            entries={line[len(tag):] for line in audit.splitlines() if line.startswith(tag+prefix)}
            self.assertEqual(entries,names)
        for n in ['all_lengths','maximizers','three_unique','between','eventually_loses']:
            self.assertIn(prefix+n,names)


class SparseEndsProofs(unittest.TestCase):
    @staticmethod
    def read(path):
        return (v.ROOT/path).read_text(encoding='utf-8-sig')

    def test_polynomial_sign(self):
        import sparse_ends as se
        # z^2 (2-2z+z^2) and a perturbed polynomial with a root at 1/2.
        self.assertTrue(se.gap_positive((0,0,2,-2,1),1,2))
        self.assertFalse(se.gap_positive((0,0,2,-4,0),1,2))
        self.assertFalse(se.gap_positive((0,0,-1,3,0),1,2))

    def test_all_light_edges(self):
        import sparse_ends as se
        for n in range(2,200):
            a,b=se.light_edge(n)
            p=lambda k: (n-1)**2*k**4+8*b*b*k*k
            self.assertLess(p(a-1),4*b**4)
            self.assertGreaterEqual(p(a),4*b**4)

    def test_gap_identity(self):
        import sparse_ends as se
        for a,b in [(1,1),(1,2),(17,20),(10,9),(1,512),(7,999999)]:
            for n in range(3,151):
                self.assertEqual(se.gap(a,b,n),se.product(a,b,n))

    def test_large_thresholds(self):
        import sparse_ends as se
        for z,n in [('1/512',1429154),('1/1000',5457795),('1/1231',8272323)]:
            self.assertEqual(se.cutoff(z),n)
            self.assertEqual(se.binary_cutoff(z),n)
            self.assertEqual(se.cutoff('2/'+str(2*int(z.split('/')[1]))),n)
            self.assertEqual(se.names(z,n-1),('ends',))
            self.assertNotIn('ends',se.names(z,n+1))

    def test_exact_cutoff_table(self):
        import sparse_ends as se
        import csv
        self.assertEqual(se.table().decode('ascii'),self.read('evidence/sparse-ends.csv'))
        rows=list(csv.DictReader(se.table().decode('ascii').splitlines()))
        self.assertEqual((len(rows),sum(int(r['tie']) for r in rows)),(20,10))
        for r in rows:
            self.assertLess(int(r['gap_before']),0)
            self.assertGreater(int(r['gap_next']),0)
            self.assertLessEqual(int(r['gap_last']),0)

    def test_recursive_ties(self):
        import sparse_ends as se
        for m,u in se.pell_pairs(32):
            d=(m-1)**2+m*u
            self.assertEqual((3*m-2)**2-3*u*u,-2)
            self.assertEqual(se.names(f'1/{m}',2*d+1),('ends',f'C({d},{d})'))
            self.assertEqual(se.names(f'1/{m}',2*d+2),(f'C({d},{d+1})',f'C({d+1},{d})'))

    def test_descent(self):
        import sparse_ends as se
        x,y=89,153
        for m,u in se.pell_pairs(20):
            self.assertEqual((7*m-4*u-4,7*u-12*m+8),(x,y))
            self.assertLess(x,m)
            x,y=m,u
        self.assertEqual(se.scan(20000),([(1231,2131),(17137,29681)],[]))

    def test_bracket_grid(self):
        import sparse_ends as se
        for n in range(1429155,1429176):
            a,c,b=se.bracket(n)
            self.assertEqual(c,a+1)
            self.assertLess(se.product(a,b,n),0)
            self.assertGreater(se.product(c,b,n),0)
            self.assertLess(se.bracket(n+1)[1],a)

    def test_binary_agreement(self):
        import sparse_ends as se
        for j in range(1,32):
            z=se.Fraction(10**j-1,513*10**j+7)
            self.assertEqual(se.binary_cutoff(z),se.cutoff(z))
            self.assertNotIn('ends',se.names(z,se.cutoff(z)+1))

    def test_domain(self):
        import sparse_ends as se
        for z in ['0','-2/1024','1/511','3/512','1/0']:
            with self.assertRaises((ValueError,ZeroDivisionError)):
                se.cutoff(z)
        with self.assertRaises(ValueError): se.bracket(1429154)
        with self.assertRaises(ValueError): se.names('1/512',2)
        self.assertEqual(se.names('1/512',10**20),('ends excluded',))
        self.assertEqual(se.names('1/1000',5500001)[0][:2],'C(')
        self.assertEqual(se.names('1/1000',5500002),('ends excluded',))

    def test_small_direct(self):
        import sparse_ends as se
        for n in range(3,7):
            _,out=se.census(n)
            i,j=(n-1)//2,n//2
            w=se.central(i,j)
            self.assertEqual(w[::-1],se.central(j,i))
            self.assertEqual(sum(w),2*n)
            self.assertEqual(len(w),n)
            for a,b in [(1,1),(1,2),(3,4),(1,512)]:
                f=lambda v: sum(a**h*b**(6-h)*c for h,c in out[v].items())
                self.assertEqual(f(w)-f(se.ends(n)),a*a*se.gap(a,b,n))

    def test_light_log(self):
        log=self.read('evidence/sparse-ends.log')
        for line in ['pairs = 1140573','vectors = 145077','strict gaps = 145070',
                     'sparse rivals = 664','two placements = 84','three splits = 21',
                     'Odd lengths [1231, 17137, 238679]','Even lengths [] (finite scan only)',
                     '20 stored cutoff rows verified']:
            self.assertIn(line,log)

    def test_ends_lean(self):
        paths=sorted((v.ROOT/'lean/WordBases').glob('FoldEnds*.lean'))
        self.assertEqual(len(paths),48)
        prefix='WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds.'
        names=set()
        for p in paths:
            src=p.read_text('utf-8')
            self.assertIn('namespace '+prefix[:-1],src)
            names.update(prefix+t for t in re.findall(r'^theorem +(\S+)',src,re.M))
        self.assertEqual(len(names),228)
        audit=self.read('lean/Audit.lean').splitlines()
        for tag in ['#check ','#print axioms ']:
            found=[s[len(tag):] for s in audit if s.startswith(tag+prefix)]
            self.assertEqual(sorted(found),sorted(names))
        for name in ['sparse','light_maximum','many','window_maximum','odd_classification',
                     'fixed_length','cutoff_estimate','even_real_ties','last_length','explicit_crossing']:
            self.assertIn(prefix+name,names)
        self.assertIn('public import WordBases.FoldEndsClassification',self.read('lean/WordBases.lean'))

    def test_range_strings(self):
        self.assertIn('1429155 ≤ n',self.read('lean/WordBases/FoldEndsTransition.lean'))
        self.assertIn('z ≤ 1/512',self.read('lean/WordBases/FoldEndsWindow.lean'))
        self.assertIn('11/2',self.read('lean/WordBases/FoldEndsRectangle.lean'))
        self.assertIn('Tie (1/1231) 4136161',self.read('lean/WordBases/FoldEndsOdd.lean'))
        self.assertIn('cutoff (1/1000) = 5457795',self.read('lean/WordBases/FoldEndsExamples.lean'))

    def test_ends_paper(self):
        self.assertTrue((v.ROOT/'output/pdf/sparse-ends.pdf').read_bytes().startswith(b'%PDF-'))
        for f in ['README.md','notes/REPLICATION.md','notes/sparse-ends.md']:
            for label in ['sparse-ends.pdf','ends.html','sparse_ends.py']:
                self.assertIn(label,self.read(f))

    def test_ends_reader(self):
        check=json.loads(self.read('evidence/ends-browser.json'))
        self.assertTrue(check['offline'])
        self.assertEqual(check['requests']+check['errors'],[])
        self.assertEqual(check['csvRows'],20)
        self.assertGreaterEqual(check['cutoffs'],1000)
        self.assertGreaterEqual(check['brackets'],100)
        self.assertGreaterEqual(len(check['sizes']),10)
        page=self.read('ends.html')
        for k in ['Transition','Classification','Cutoff','Window','Examples']:
            self.assertIn(f'FoldEnds{k}.lean',page)

class SupportSwitches(unittest.TestCase):
    @staticmethod
    def read(path):
        return (v.ROOT/path).read_text(encoding='utf-8-sig')

    @classmethod
    def setUpClass(cls):
        import support_switches as t
        cls.t=t

    def test_homogeneous_score(self):
        t=self.t
        for p in [(0,0,4,0,6,0,1),(2,0,0,1),(-2,1,-1),(1,)]:
            for a,b in [(0,1),(9,7),(2,2),(371,999)]:
                self.assertEqual(t.score(p,a,b),
                    sum(c*a**j*b**(len(p)-1-j) for j,c in enumerate(p)))

    def test_interval_transforms(self):
        t=self.t
        p=(-7,9,4,0,-3)
        for a,b in [(0,4),(7,15),(8,None)]:
            q=t.transform(p,a,b,5)
            for x in range(6):
                A,D=(a+5*x,5) if b is None else (a+b*x,5*(1+x))
                self.assertEqual(t.score(q,x,1),t.score(p,A,D))

    def test_strict_endpoints(self):
        t=self.t
        self.assertTrue(t.positive((0,1),0,1,1))
        self.assertTrue(t.positive((-1,1),2,None,1))
        self.assertFalse(t.positive((0,0),0,None))
        self.assertFalse(t.positive((1,-1),0,1,1))
        self.assertFalse(t.positive((-1,1),1,None,1))
        self.assertFalse(t.positive((1,-4,3),0,1,1))
        with self.assertRaises(ValueError):
            t.transform([1],1,1,4)

    def test_isolated_cells(self):
        t=self.t
        self.assertEqual(t.isolate((2,0,3,0,0,0,0),(0,0,4,0,6,0,1)),
                         (695421901110,695421901111))
        for p in [(2,0,3),(0,4,-1),(0,4,0)]:
            with self.assertRaises(ValueError):
                t.isolate((2,0,0),p)

    def test_skipped_size(self):
        t=self.t
        count,f=t.small(4)
        self.assertEqual((count,len(f)),(441,32))
        c,x,_=t.diagram(f)
        self.assertEqual([f[h] for h in c],[[(4,0,0,4)],[(2,2,2,2)]])
        self.assertEqual(len(x),1)

    def test_mirror_interval(self):
        t=self.t
        _,f=t.small(5)
        c,x,_=t.diagram(f)
        self.assertEqual(len(x),2)
        self.assertEqual(set(f[c[1]]),{(2,2,3,0,3),(3,0,3,2,2)})
        self.assertEqual(c[1],max(f,key=lambda p:t.score(p,7,10)))

    def test_samples_need_certificate(self):
        t=self.t
        # A hidden middle winner between the 0.1 and 0.66 samples.
        f={(1,0,0):[],(0,6,0):[],(0,0,17):[]}
        with self.assertRaisesRegex(ValueError,'uncertified competitor'):
            t.diagram(f)

    def test_switch_table(self):
        t=self.t
        import csv
        rows=list(csv.DictReader(self.read('evidence/support-switches.csv').splitlines()))
        self.assertEqual(len(rows),17)
        self.assertEqual(sum(bool(r['next_lower_in_trillionths']) for r in rows),10)
        for r in rows:
            n=int(r['n'])
            self.assertEqual(len(r['coefficients_from_h2'].split()),2*n-1)
            for w in r['vectors'].split('|'):
                v=list(map(int,w.split()))
                self.assertEqual((len(v),sum(v),sum(x>0 for x in v)),(n,2*n,int(r['support'])))
        self.assertIn(self.read('evidence/support-switches.csv').strip(),self.read('switches.html'))

    def test_limit_ties(self):
        t=self.t
        self.assertEqual(t.leaders(0),(1,))
        self.assertEqual(t.leaders(5),(1,))
        self.assertEqual(t.leaders(t.Q(11,2)),(2,))
        for r in range(2,15):
            x=t.junction(r)
            self.assertEqual(t.leaders(x),(r,r+1))
            self.assertLess(t.junction(r),t.junction(r+1))

    def test_rank_exchange(self):
        t=self.t
        for r in range(2,14):
            for x in [t.Q(1,7),t.Q(11,3),t.Q(37),t.junction(r)]:
                self.assertEqual(t.branch(x,r+1)-t.branch(x,r),x**r*(x-t.junction(r))/(r+1)**(r+1))

    def test_grid_margins(self):
        t=self.t
        a,b,B,g=t.endpoints(2,t.RADIUS)
        self.assertEqual((a,b,B),(t.Q(67499,10000),t.Q(67501,10000),7))
        self.assertGreater(g,t.RADIUS)
        self.assertEqual(t.constants(7),(16384,536903692))
        self.assertEqual(t.validate(2,t.RADIUS,7*10**26+1),(a,b))

    def test_bound_is_sufficient(self):
        t=self.t
        self.assertEqual(t.sufficient(2),522327469384772829789152505)
        for r in [2,3,8,16,32]:
            for radius in [t.RADIUS,t.Q(1,10**12)]:
                n=t.sufficient(r,radius)
                self.assertEqual(t.validate(r,radius,n),t.validate(r,radius,n+10))
                with self.assertRaises(ValueError):
                    t.validate(r,radius,n-1)

    def test_reject_bad_parameters(self):
        t=self.t
        for f,args in [(t.small,(1,)),(t.small,(9,)),(t.branch,(4,0)),(t.junction,(1,)),
                       (t.leaders,(-1,)),(t.endpoints,(2,0)),(t.endpoints,(2,2)),
                       (t.pattern,(4,2)),(t.witness,(100,3,t.Q(1,10))),
                       (t.validate,(2,t.RADIUS,1))]:
            with self.assertRaises(ValueError):
                f(*args)

    def test_integer_rounding(self):
        t=self.t
        for r in range(2,12):
            for n in range(r*r+1,r*r+1+2*r):
                k,d,p,v=t.pattern(n,r)
                self.assertEqual(p[1:],tuple(n-1-i*k for i in reversed(range(r))))
                self.assertEqual(v,(d,d+k+1)+(2*k,)*(r-2)+(k+1,))
                self.assertLessEqual(d,k)
                self.assertEqual(len(set(p)),r+1)

    def test_credit_by_count(self):
        t=self.t
        for n in [5,6,7]:
            _,f=t.small(n)
            k,d,p,w=t.pattern(n,2)
            v=tuple(dict(zip(p,w)).get(i,0) for i in range(n))
            c,= [c for c,vs in f.items() if v in vs]
            self.assertGreaterEqual(c[3],2*k)
            self.assertGreaterEqual(c[4],(d-1)*k)

    def test_growth_comparison(self):
        t=self.t
        for j in range(1,10):
            x=t.Q(j,10)
            for h in range(2,13):
                self.assertLessEqual((2-x)*x**h, x**12+(1-x)*2**12*(x/2)**h)

    def test_switch_theorems(self):
        paths=sorted((v.ROOT/'lean/WordBases').glob('FoldDilute*.lean'))
        self.assertEqual(len(paths),34)
        prefix='WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.'
        names=set()
        for p in paths:
            src=p.read_text('utf8')
            self.assertIn('namespace '+prefix[:-1],src)
            names.update(prefix+t for t in re.findall(r'^theorem +(\S+)',src,re.M))
        self.assertEqual(len(names),159)
        audit=self.read('lean/Audit.lean').splitlines()
        for tag in ['#check ','#print axioms ']:
            found=[s[len(tag):] for s in audit if s.startswith(tag+prefix)
                   and not s.startswith(tag+prefix+'Correction.')]
            self.assertEqual(sorted(found),sorted(names))
        for name in ['sandwich','gain','zones','support_stable','joint_limit','half_defect',
                     'monotone_support','switch_between','finite_segment','Segment.interval_iff',
                     'explicit_second','first_threshold','effective_rate']:
            self.assertIn(prefix+name,names)
        self.assertIn('public import WordBases.FoldDiluteTheorem',self.read('lean/WordBases.lean'))

    def test_switch_reader(self):
        ui=json.loads(self.read('evidence/switches-browser.json'))
        self.assertTrue(ui['offline'])
        self.assertEqual(ui['protocol'],'file:')
        self.assertEqual(ui['errors']+ui['requests'],[])
        self.assertEqual([ui[k] for k in ['pairs','vectors','csvRows','weights','edges','samples',
                         'guarantees','links']],[1140573,145077,17,8400,20,2501,62,11])
        self.assertGreaterEqual(len(ui['sizes']),16)

    def test_switch_log(self):
        log=self.read('evidence/support-switches.log')
        for line in ['comparisons = 23820','cuts = 10','pairs = 1140573','polynomials = 3994',
                     'vectors = 145077','62 brackets, 527 rounded witnesses',
                     'Exact monomial checks = 3321','Finite diagram verified for all z > 0']:
            self.assertIn(line,log)

    def test_switch_paper(self):
        self.assertTrue((v.ROOT/'output/pdf/support-switches.pdf').read_bytes().startswith(b'%PDF-'))
        for f in ['README.md','notes/REPLICATION.md','notes/support-switches.md']:
            for label in ['support-switches.pdf','switches.html','support_switches.py']:
                self.assertIn(label,self.read(f))


class TransitionShift(unittest.TestCase):
    @staticmethod
    def read(path):
        return (v.ROOT/path).read_text(encoding='utf-8-sig')

    @classmethod
    def setUpClass(cls):
        import transition_shift as t
        cls.t=t

    def test_square_intervals(self):
        t=self.t
        for d in [1,3,67,10**35]:
            for k in range(81):
                x=t.Q(k,9)
                a,b=t.square_cell(x,d)
                self.assertTrue(0<=a<=b and a*a<=x<=b*b and (b-a)*d<=1)
                self.assertEqual(a==b,a*a==x)
        self.assertEqual(t.square_cell(0,5),(0,0))
        with self.assertRaises(ValueError):
            t.square_cell(-1,10)

    def test_balanced_difference(self):
        for n in range(3,40):
            for a,b in ((1,3),(1,512),(516,10**8),(0,9)):
                N=n-1
                y=(N-2)*a*a+4*a*b
                self.assertEqual(4*self.t.comparison(n,a,b),
                                 y*y-(N%2)*a**4-4*b*b*(2*b*b+N*a*a))

    def test_odd_root_exact(self):
        n=8272323
        t=self.t
        self.assertEqual(t.comparison(n,1,1231),0)
        self.assertEqual(t.crossing_cell(n,512*1231),(t.Q(1,1231),)*2)
        a,b=t.first(n)['exact']
        self.assertLess(a,t.Q(1,1231))
        self.assertLess(t.Q(1,1231),b)

    def test_smallest_length(self):
        t=self.t
        a=t.first(t.FIRST)
        self.assertLess(a['translated'][1],a['exact'][0])
        self.assertLess(a['exact'][1],a['nominal'][0])
        self.assertLess(a['exact'][1],t.Q(1,512))
        self.assertGreater(a['nominal'][0],t.Q(1,512))

    def test_first_grid_signs(self):
        for n in range(1429155,1429225):
            d=self.t.first(n)
            l,h=(int(z*d['grid']) for z in d['exact'])
            self.assertLessEqual(self.t.comparison(n,l,d['grid']),0)
            self.assertGreaterEqual(self.t.comparison(n,h,d['grid']),0)
            self.assertIn(h-l,[0,1])

    def test_limit_ratio(self):
        t=self.t
        u,v=t.square_cell(3,10**45)
        k=t.first(10**80)['coefficient']
        self.assertTrue(1<k[0]<=k[1]<4)
        for a in k:
            for w in (u,v):
                self.assertLess(abs(a-(12+4*w)/9),t.Q(1,10**36))

    def test_precision_domains(self):
        t=self.t
        for n in [1429154,10**200+1]:
            with self.assertRaises(ValueError):
                t.first(n)
        for r,d in [(1,1),(33,9),(2,0),(2,1001)]:
            with self.assertRaises(ValueError):
                t.exponent(r,d)
        with self.assertRaises(ValueError):
            t.crossing_cell(1500000,513)

    def test_integer_outward(self):
        self.assertEqual(self.t.decimal_cell((self.t.Q(1,3),self.t.Q(2,3)),5),
                         ('0.33333','0.66667'))
        self.assertEqual(self.t.decimal_cell((1,2),3),('1.000','2.000'))
        with self.assertRaises(ValueError):
            self.t.decimal_cell((2,1),2)

    def test_bound_constants(self):
        t=self.t
        self.assertEqual(t.fine_limit(7),t.Q(1,2**242))
        self.assertEqual(t.errors(7,3)[0],448)
        self.assertEqual(t.radius(7,2),3325734998020516)
        self.assertLess(t.radius(7,2),10**15*t.Q(27,4))
        for B in range(2,13):
            for r in range(2,9):
                e=4**B
                self.assertEqual(t.errors(B,r)[1],4*((e+1)**r-1)+4*(e+6))

    def test_exponent_decisions(self):
        t=self.t
        for r in range(2,33):
            last=0
            for d in t.PLACES:
                L=t.exponent(r,d)
                self.assertGreaterEqual(L,last)
                self.assertTrue(all(y < 2**L for y in t.tests(r,d)))
                self.assertTrue(any(y >= 2**(L-1) for y in t.tests(r,d)))
                last=L

    def test_margin_coverage(self):
        t=self.t
        for r in range(2,12):
            N=2**t.exponent(r,60)
            gamma=t.previous.junction(r)
            lo,hi=t.previous.validate(r,t.DELTA,N+1)
            self.assertEqual((lo,hi),(gamma-t.DELTA,gamma+t.DELTA))
            self.assertLess(81*gamma/N,t.DELTA**2)
            self.assertGreater(N*gamma,9)

    def test_edge_capacity(self):
        t=self.t
        for a in range(7):
            for b in range(a+1,14):
                for s in range(2*a+2,2*b+1):
                    self.assertEqual(len(t.core(a,b,s)),b-a-abs(s-(a+b+1)))
        self.assertEqual(t.edge_table(),(8294,15260,2))

    def test_no_defect(self):
        t=self.t
        for j,i,k in self.t.combinations(range(11),3):
            self.assertEqual(t.edge_check(j,i,k,j+i+1,i+k+1),(0,0))
        with self.assertRaises(ValueError):
            t.edge_check(1,2,3,3,6)

    def test_boundary_count(self):
        t=self.t
        d,c=t.chain([2,3,2])
        self.assertEqual(d,{0:2,2:6,5:6,7:2})
        self.assertEqual(c,{6:12,7:12,8:3})
        d,c=t.chain([2,3])
        self.assertEqual((d,c),({0:2,2:7,5:3},{4:4,5:6,6:2}))
        with self.assertRaises(ValueError):
            t.chain([1,0,2])

    def test_other_representations(self):
        t=self.t
        d,c=t.chain([1,1,1])
        self.assertEqual(c,{6:4})
        weights=t.census(4)[1][tuple(d.values())]
        self.assertEqual(weights,{4:4,6:4})

    def test_rounding_residues(self):
        t=self.t
        for r in range(2,8):
            D=4**(r+4)
            for j in range(r):
                a,b=t.rounded(r*D**2+j+1,r,t.Q(1,D))
                self.assertTrue(1<=a<=b)
        with self.assertRaises(ValueError):
            t.rounded(8,4,t.Q(1,3))

    def test_shift_catalogues(self):
        self.assertEqual(self.t.first_table(),self.read('evidence/shift-first.csv'))
        text=self.t.certificate_table()
        self.assertEqual(text,self.read('evidence/shift-powers.csv'))
        self.assertIn(text.strip(),self.read('motion.html'))

    def test_shift_declarations(self):
        files=sorted((v.ROOT/'lean/WordBases').glob('FoldShifted*.lean'))
        self.assertEqual(len(files),35)
        ns='WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.'
        names=[]
        for file in files:
            source=file.read_text('utf8')
            self.assertIn('namespace '+ns[:-1],source)
            names.extend(ns+n for n in re.findall(r'^theorem +(\S+)',source,re.M))
        self.assertEqual((len(names),len(set(names))),(130,130))
        for tag in ['#check ','#print axioms ']:
            found=[s[len(tag):] for s in self.read('lean/Audit.lean').splitlines() if s.startswith(tag+ns) and not s.startswith((tag+ns+'FourSite.',tag+ns+'Growth.'))]
            self.assertEqual(sorted(found),sorted(names))
        for name in ['edge_cost','through_link','corrected','triple_exact','uniform_profile','support_test',
                     'shift_rate','decision','second_four','precision','first_sharp','simultaneous']:
            self.assertIn(ns+name,names)
        self.assertIn('public import WordBases.FoldShiftedTheorem',self.read('lean/WordBases.lean'))

    def test_shift_reader(self):
        d=json.loads(self.read('evidence/motion-browser.json'))
        self.assertTrue(d['offline'])
        self.assertEqual(d['protocol'],'file:')
        self.assertEqual(d['requests']+d['errors'],[])
        self.assertEqual([d[k] for k in ['links','rows','guarantees','brackets','probes','rejected']],
                         [10,12,124,326,4812,8])
        self.assertGreaterEqual(len(d['sizes']),17)

    def test_shift_evidence(self):
        log=self.read('evidence/transition-shift.log')
        for s in ['Rounded witnesses 527','Small chains 120 exact 21 ordered pairs 1140564',
                  'Neighboring cuts 8294 one-row edges 15260','All transition-shift checks passed']:
            self.assertIn(s,log)
        self.assertTrue((v.ROOT/'output/pdf/transition-shift.pdf').read_bytes().startswith(b'%PDF-'))
        for f in ['README.md','notes/REPLICATION.md','notes/transition-shift.md']:
            for label in ['transition-shift.pdf','motion.html','transition_shift.py']:
                self.assertIn(label,self.read(f))


class FourSites(unittest.TestCase):
    @staticmethod
    def read(path):
        return (v.ROOT/path).read_text(encoding='utf-8-sig')

    @classmethod
    def setUpClass(cls):
        import four_sites as t
        cls.t=t

    def test_complete_small_census(self):
        total=tuple(map(sum,zip(*(self.t.small(n) for n in range(4,9)))))
        self.assertEqual(total,(1140500,145046,21915,35))

    def test_endpoint_transfer(self):
        t=self.t
        self.assertEqual(t.transfer(4,t.word(1,1,1)),{4:4,6:4})
        self.assertEqual(t.transfer(5,t.word(1,1,2)),{4:2,5:2,6:4,7:2})
        self.assertEqual(t.transfer(5,((0,5),(2,1))),{})

    def test_formula_all_gaps(self):
        t=self.t
        tests=0
        for a in range(1,19):
            for b in range(1,20-a):
                for c in range(1,21-a-b):
                    self.assertEqual(t.transfer(a+b+c+1,t.word(a,b,c)),t.coefficients(a,b,c))
                    self.assertEqual(t.coefficients(c,b,a),t.coefficients(a,b,c))
                    tests+=1
        self.assertEqual(tests,1140)

    def test_bad_arguments(self):
        t=self.t
        for f,args in [(t.word,(0,1,2)),(t.triple,(1,-1)),(t.scores,(t.START,0,1)),
                       (t.scores,(t.START,1,9999)),(t.scores,(t.START,1,20000)),
                       (t.second,(t.START-1,)),(t.second,(10**200+1,)),(t.decimal,((2,1),))]:
            with self.assertRaises(ValueError):
                f(*args)

    def test_center_coordinates(self):
        t=self.t
        for n,p,q in [(t.START,1,10000),(675054001,5,50002),(675000002,2,20001)]:
            a=t.scores(n,p,q)[0]
            self.assertLessEqual(3*a*p,n*p-2*q)
            self.assertLess(n*p-2*q,3*(a+1)*p)
            self.assertGreaterEqual(n-1-2*a,3)
            for word in t.winners(n,p,q):
                self.assertEqual(sum(x for _,x in word),2*n)
                self.assertEqual([word[0][0],word[-1][0]],[0,n-1])

    def test_big_unique_example(self):
        t=self.t
        example=((0,224993334),(224993334,450006667),(450006666,450006667),(675000000,224993334))
        self.assertEqual(t.independent(t.START,1,10000),(example,))
        self.assertEqual(t.gap_test(224993333,225013334,1,10000),425013332)

    def test_two_mirrors(self):
        t=self.t
        self.assertEqual(set(t.independent(675000002,2,20001)),
                         {t.triple(337500000,337500001),t.triple(337500001,337500000)})
        self.assertEqual(len(t.independent(t.START,2,20001)),1)

    def test_rounding_trap(self):
        t=self.t
        n,p,q=675054001,5,50002
        a,y,u,w=t.scores(n,p,q)
        self.assertEqual(t.Q(n*p-2*q,3*p)-a,t.Q(2,5))
        self.assertGreater(w,u)
        self.assertGreater(w,y)
        self.assertEqual(t.independent(n,p,q),(t.word(225011334,225031332,225011334),))

    def test_rational_scaling(self):
        t=self.t
        n=675054001
        a,g,u,w=t.scores(n,5,50002)
        for k in [2,17,10**48]:
            self.assertEqual(t.scores(n,5*k,50002*k),(a,g*k**4,u*k**4,w*k**4))

    def test_shape_crossing(self):
        t=self.t
        n,a,l,r=t.shape_bracket()
        self.assertEqual((n,a),(675054001,225011333))
        self.assertTrue(0<r-l<=t.Q(1,10**45))
        for z,w in [(l,a),(r,a+1)]:
            self.assertEqual(t.independent(n,z.numerator,z.denominator),(t.word(w,n-1-2*w,w),))
        self.assertLess(t.second(n)['exact'][1],l)

    def test_paper_intervals(self):
        t=self.t
        for n,d,left,right in [(t.START,30,99997036855997962957195212,99997036855997962957195213),
                               (675054001,28,999952781003324042211893,999952781003324042211894)]:
            lo,hi=(t.second(n)['exact'] if n==t.START else t.shape_bracket()[2:])
            self.assertLess(t.Q(left,10**d),lo)
            self.assertLess(hi,t.Q(right,10**d))

    def test_decimal_directions(self):
        t=self.t
        self.assertEqual(t.decimal((-t.Q(5,7),-t.Q(5,7)),3),('-0.715','-0.714'))
        self.assertEqual(t.decimal((0,0),2),('0.00','0.00'))

    def test_certificates(self):
        t=self.t
        self.assertEqual(len(t.LENS),18)
        self.assertEqual(t.TABLE.read_bytes(),t.table().encode('ascii'))
        for n in t.LENS:
            u=t.second(n)
            lo,hi=u['exact']
            self.assertTrue(t.LEFT<(n-1)*lo**2<=(n-1)*hi**2<t.GAMMA)
            self.assertIn((hi-lo)*u['grid'],(0,1))
            self.assertLessEqual(t.sign_at(n,lo.numerator,lo.denominator),0)
            self.assertGreaterEqual(t.sign_at(n,hi.numerator,hi.denominator),0)

    def test_critical_probe(self):
        t=self.t
        for k in [1,10,100,10**5,10**18]:
            n=t.START-1
            N=n*k*k
            p=67500*k-2
            self.assertGreater(t.sign_at(N+1,p,N),0)
            self.assertLess(t.second(N+1)['exact'][1],t.Q(p,N))

    def test_first_expansion(self):
        t=self.t
        for n in t.LENGTHS:
            a,b=t.first_check(n)
            self.assertTrue(-2<a<=b<-1)
        self.assertTrue(t.Q(-124863,100000)<a<=b<t.Q(-124862,100000))

    def test_second_expansion(self):
        t=self.t
        for n in t.LENS:
            m=t.second(n)
            a,b=m['coefficient']
            s,S=m['nominal']
            self.assertTrue(-t.Q(1520,729)-20*S<a<=b<-t.Q(1520,729)+20*S)
            self.assertGreater(m['travel'][0],2+S)
        self.assertLess(abs(a+t.Q(1520,729)),t.Q(1,10**55))

    def test_more_lengths(self):
        t=self.t
        for n in [t.START+103*i for i in range(32)]+[10**200]:
            lo,hi=t.second(n)['exact']
            self.assertLess(hi,t.second(n)['nominal'][0])
            self.assertLessEqual(lo,hi)

    def test_four_declarations(self):
        files=sorted((v.ROOT/'lean/WordBases').glob('FoldQuartet*.lean'))
        self.assertEqual(len(files),41)
        ns='WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.'
        names=[]
        for file in files:
            source=file.read_text('utf8')
            self.assertIn('namespace '+ns[:-1],source)
            names.extend(ns+n for n in re.findall(r'^theorem +(\S+)',source,re.M))
        self.assertEqual((len(names),len(set(names))),(171,171))
        for tag in ['#check ','#print axioms ']:
            found=[s[len(tag):] for s in self.read('lean/Audit.lean').splitlines() if s.startswith(tag+ns) and not s.startswith(tag+ns+'Movement.')]
            self.assertEqual(sorted(found),sorted(names))
        for name in ['exact_mass','symmetric','four_exact','classify','uniform','window','second',
                     'first_limits','second_limits','example_long','second_switch','test','gap_difference']:
            self.assertIn(ns+name,names)
        self.assertIn('public import WordBases.FoldQuartetTheorem',self.read('lean/WordBases.lean'))

    def test_four_reader(self):
        t=self.t
        d=json.loads(self.read('evidence/quartet-browser.json'))
        self.assertTrue(d['offline'])
        self.assertEqual(d['protocol'],'file:')
        self.assertFalse(d['requests']+d['errors'])
        self.assertEqual([d[k] for k in ('links','brackets','probes','switches','rejected')],[10,18,2412,768,12])
        self.assertEqual(len(d['sizes']),20)
        l,r,q,a,b=map(int,d['tie'])
        self.assertEqual(t.shape_bracket(),(675054001,a,t.Q(l,q),t.Q(r,q)))
        self.assertEqual(2*a+b,675054000)

    def test_four_documentation(self):
        log=self.read('evidence/four-sites.log')
        for text in ['1140500 145046 21915 35','through length 21 1140','Rational zone probes 738',
                     'Second-switch certificates 18','All four-site checks passed']:
            self.assertIn(text,log)
        self.assertTrue((v.ROOT/'output/pdf/four-sites.pdf').read_bytes().startswith(b'%PDF-'))
        for f in ['README.md','notes/REPLICATION.md','notes/four-sites.md']:
            for label in ['four-sites.pdf','quartet.html','four_sites.py']:
                self.assertIn(label,self.read(f))


class GapSwitches(unittest.TestCase):
    @staticmethod
    def read(path):
        return (v.ROOT/path).read_text(encoding='utf-8-sig')

    @classmethod
    def setUpClass(cls):
        import gap_switches as t
        cls.t=t

    def test_length_bounds(self):
        t=self.t
        for value in [t.START-1,t.MAX_N+1,True,'675054001',10.0**10,t.Q(t.START)]:
            with self.assertRaises(ValueError):
                t.indices(value)
        for n in [t.START,t.MAX_N]:
            self.assertGreater(t.indices(n)[0],0)

    def test_domain(self):
        t=self.t
        for u,w in [(t.X0,t.X0),(t.X1,t.X0),(6,t.X1),(t.X0,7),(6.75,t.X1)]:
            with self.assertRaises(ValueError):
                t.arc(t.FULL,u,w)
        with self.assertRaises(ValueError):
            t.arc(t.START)
        self.assertEqual(t.edge(t.START),t.X0)
        self.assertEqual(t.edge(t.FULL),t.X1)

    def test_surd(self):
        t=self.t
        for a in range(-7,8):
            for b in range(-5,6):
                for d in [0,1,3,12]:
                    self.assertEqual(t.surd(t.Q(a,5),t.Q(b,7),t.Q(d*d,9)),
                                     t.sign(21*a+5*b*d))
        with self.assertRaises(ValueError):
            t.surd(1,0,-1)

    def test_quadratic_field(self):
        t=self.t
        for d in [2,7,t.Q(355,113),10**91+5]:
            v,w=(5,-11),(5,11)
            self.assertEqual(t.pair(v,w,d),(25-121*d,0))
            self.assertEqual(t.plus(t.pair(v,v,d),t.pair(w,w,d)),(50+242*d,0))
            self.assertEqual(t.surd(3,-2,d),t.sign(9-4*d))

    def test_first_block(self):
        t=self.t
        n,m=675023749,675063748
        self.assertEqual([t.indices(n+j)[1]-t.indices(n+j)[0] for j in range(-3,7)],
                         [0,0,0,1,0,0,1,0,0,1])
        for k in [n-3,n-2,n-1,n,n+3,m-3,m,m+1,m+2,m+3]:
            self.assertEqual(t.block(k,20002),n<=k<=m and k%3==n%3)
            self.assertEqual(t.indices(k)[1]-t.indices(k)[0],int(t.block(k,20002)))

    def test_neighbors(self):
        t=self.t
        for n in t.LENGTHS:
            a,b=t.indices(n)
            for k in [a-1,a,b,b+1]:
                self.assertEqual(t.block(n,n-3*k),a<=k<b)
            self.assertEqual((t.cubic_sign(n,a-1),t.cubic_sign(n,a)),(-1,1))

    def test_width_cutoffs(self):
        t=self.t
        for h,c,r in [(57,17,1305),(89,31,4465)]:
            for d in list(range(20004,20104))+[10**90+10]:
                n=(27*d*d-h*d+c)//16
                self.assertEqual(t.width(n,h,c,r),d-1)
                self.assertEqual(t.width(n+1,h,c,r),d)

    def test_moving_families(self):
        t=self.t
        for k in [1667,1668,20100,10**15-1,10**91]:
            n=243*k*k+1
            u,w=81*k*k-4*k,81*k*k-10*k
            self.assertEqual(t.indices(n),(u,u))
            self.assertEqual(t.indices(n-18*k),(w,w+1))

    def test_actual_cut(self):
        t=self.t
        for n in (675054001,675054002,10**12+1,10**50):
            a,b=t.indices(n)
            for z in t.old.second(n)['exact']:
                j,_,l,r=t.old.scores(n,z.numerator,z.denominator)
                self.assertNotEqual(l,r)
                self.assertEqual(a,j+int(r>l))
            self.assertEqual(t.scaled_index(n,t.X0),b)

    def test_vectors(self):
        t=self.t
        for n in t.LENGTHS:
            a,b,c=t.schedule(n)
            self.assertTrue(0<a<=b<=a+1 and b<=c)
            for k in [a,b,c]:
                x=t.vector(n,k)
                self.assertEqual(x,t.old.word(k,n-1-2*k,k))
                self.assertEqual(sum(i for _,i in x),2*n)
        for k in [0,675054000//2]:
            with self.assertRaises(ValueError):
                t.vector(675054001,k)

    def test_twenty(self):
        t=self.t
        n=10**12+1
        a,b,c=t.schedule(n)
        self.assertEqual((a,b,c),(333333076733,333333076734,333333076753))
        for j in range(a,c):
            D,H,C=t.audit_root(n,j)
            r=n-j-2
            self.assertTrue(r*r<D<(r+1)**2)
            self.assertEqual(D-4*H*H,6*C)
            self.assertNotEqual(H,0)

    def test_rounding_switch(self):
        t=self.t
        n,a,l,r=t.old.shape_bracket()
        p,q=t.enclose(n,a,60)
        self.assertTrue(l<=p<q<=r<t.Q(5,50002))
        self.assertEqual(t.indices(n),(a,a+1))
        self.assertLess(t.old.second(n)['exact'][1],p)
        self.assertLess((n-1)*q*q,t.X0)

    def test_invalid_label(self):
        t=self.t
        n=675054001
        a,b=t.indices(n)
        for x in [0,-1,n//2,a-1,b,True]:
            with self.assertRaises(ValueError):
                t.audit_root(n,x)
        for places in [0,-1,1201,True]:
            with self.assertRaises(ValueError):
                t.enclose(n,a,places)
        with self.assertRaises(ValueError):
            t.separation(n,b,a)

    def test_additive(self):
        t=self.t
        for n in [t.FULL,10**12+1,10**30,10**180]:
            a,b,c=t.arc(n)
            for i in range(1,8):
                x=t.X0+i*t.Q(1,8000)
                u,v,m=t.arc(n,t.X0,x)
                w,z,r=t.arc(n,x,t.X1)
                self.assertEqual((u,v,z,m+r),(a,w,b,c))

    def test_rational_weights(self):
        t=self.t
        for k in range(1,48):
            z=t.Q(k,10001*k+1)
            n=1+int(t.X0/z**2)+k
            x=(n-1)*z*z
            a=t.scaled_index(n,x)
            self.assertEqual(t.old.independent(n,z.numerator,z.denominator),(t.vector(n,a),))

    def test_reciprocal(self):
        t=self.t
        for n in [10**12+1,10**20,10**80]:
            a,b,c=t.schedule(n)
            for u,w in [(a,a+1),(a,c-1),(b,c-1)]:
                l,r=t.separation(n,u,w)
                self.assertTrue(0<l<r<t.Q(3,20000))

    def test_endpoint_table(self):
        t=self.t
        self.assertEqual(len(t.LENGTHS),24)
        self.assertEqual(t.TABLE.read_bytes(),t.table().encode('ascii'))

    def test_gap_declarations(self):
        files=sorted((v.ROOT/'lean/WordBases').glob('FoldOrbit*.lean'))
        self.assertEqual(len(files),31)
        ns='WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.'
        names=[]
        for file in files:
            source=file.read_text('utf8')
            self.assertIn('namespace '+ns[:-1],source)
            names.extend(ns+n for n in re.findall(r'^theorem +(\S+)',source,re.M))
        self.assertEqual((len(names),len(set(names))),(171,171))
        for tag in ['#check ','#print axioms ']:
            found=[s[len(tag):] for s in self.read('lean/Audit.lean').splitlines() if s.startswith(tag+ns) and not s.startswith(tag+ns+'Frequency.')]
            self.assertEqual(sorted(found),sorted(names))
        for name in ['actual_winners','nominal_winner','early_exact','early_move','endpoint_indices',
                     'block_rule','block_unique','block_order','gap_difference_count','move_spec']:
            self.assertIn(ns+name,names)
        self.assertIn('public import WordBases.FoldOrbitTheorem',self.read('lean/WordBases.lean'))

    def test_gap_reader(self):
        t=self.t
        d=json.loads(self.read('evidence/gaps-browser.json'))
        self.assertEqual((d['offline'],d['protocol'],d['requests'],d['errors']),(True,'file:',[],[]))
        self.assertEqual([d[k] for k in ('links','rows','brackets','probes','rejected')],[10,24,474,4096,18])
        self.assertEqual(len(d['sizes']),23)
        a,l,r=d['tick']
        self.assertEqual((t.Q(l),t.Q(r)),t.enclose(675054001,int(a),28))

    def test_gap_documentation(self):
        log=self.read('evidence/gap-switches.log')
        for item in ['6061 509','families, lengths 2030','certificates 24','subintervals 512',
                     '1000000000001 20','All gap-switch checks passed']:
            self.assertIn(item,log)
        self.assertTrue((v.ROOT/'output/pdf/gap-switches.pdf').read_bytes().startswith(b'%PDF-'))
        for f in ['README.md','notes/REPLICATION.md','notes/gap-switches.md']:
            for label in ['gap-switches.pdf','gaps.html','gap_switches.py']:
                self.assertIn(label,self.read(f))


class EarlyFrequency(unittest.TestCase):
    @staticmethod
    def read(path):
        return (v.ROOT/path).read_text(encoding='utf-8-sig')

    @classmethod
    def setUpClass(cls):
        import early_frequency as t
        cls.t=t

    def test_inputs(self):
        t=self.t
        for v0 in [-1,True,1.0,t.Q(1),'1']:
            with self.assertRaises(ValueError):
                t.count(v0)
        for fn,args in [(t.select,(0,)),(t.interval,(3,2)),(t.cell,(20001,)),
                        (t.certificate,(t.MAX+1,)),(t.delta,(t.BASE,)),
                        (t.distribution,(t.START,1.0)),(t.distribution,(t.START,t.Q(11,10))),
                        (t.distribution,(t.CDF_LIMIT+1,0)),(t.scaled,(t.START,-1))]:
            with self.assertRaises(ValueError):
                fn(*args)

    def test_starting_point(self):
        t=self.t
        self.assertEqual([t.count(n) for n in (0,t.BASE,t.START,675023748,675023749)],[0,0,0,0,1])
        self.assertEqual(t.prefix(20001),0)
        self.assertEqual(t.cap(20001),674996249)
        self.assertEqual(t.cell(20002),(675000001,675023748,675063748,675063750,13334,700059,1140113))

    def test_first_jump(self):
        t=self.t
        self.assertEqual([t.select(i) for i in [1,10085,13334,13335]],
                         [675023749,675054001,675063748,675091253])
        self.assertEqual(t.interval(675023749,675063748),13334)
        self.assertEqual(t.interval(675063749,675091252),0)
        self.assertEqual(t.interval(675063748,675091253),2)

    def test_period_rebuilt(self):
        t=self.t
        data={}
        k=20001
        s=0
        for d in range(k+1,k+193):
            s+=t.right(d)-t.left(d)
            r=3*s-d*d+k*k
            self.assertEqual(r,t.E[d%48])
            self.assertEqual(s,t.prefix(d))
            data[d%48]=r
        self.assertEqual(tuple(data[i] for i in range(48)),t.E)
        self.assertEqual(t.check_period(),(-74,223,-57,244))

    def test_rank_near_squares(self):
        t=self.t
        for k in [20005,20021,10**9,10**32,10**91]:
            for j in range(48):
                d=k+j
                r=(d*d-t.ANCHOR)//3
                for b in range(-3,5):
                    n=t.select(r+b)
                    self.assertEqual((t.count(n-1),t.count(n)),(r+b-1,r+b))
                    self.assertEqual(t.old.indices(n)[1]-t.old.indices(n)[0],1)

    def test_large_ranks(self):
        t=self.t
        for r in [1,10**12,10**30,10**117,10**198]:
            self.assertEqual(t.select(r),t.previous_rank(r))
        self.assertEqual(t.select(10**12),5063170598826)

    def test_exact_thresholds(self):
        t=self.t
        for d in [20002,20003,20004,20019,10**17,10**54,10**99]:
            a,b,z,c,w,L,U=t.cell(d)
            self.assertEqual(t.width(c),d-1)
            self.assertEqual(t.width(c+1),d)
            self.assertEqual((t.count(b),t.count(z)),(t.prefix(d-1),t.prefix(d)))
            self.assertEqual((t.delta(b),t.delta(z)),(L,U))
            self.assertTrue(a<=b<z<=c<=z+2)
            self.assertEqual(t.interval(a,c),w)

    def test_sharp_residues(self):
        t=self.t
        for i in (417,418,10**15,10**75):
            d=48*i+4
            self.assertEqual(t.cell(d)[5],35*d-74)
            d-=1
            self.assertEqual(t.cell(d)[6],57*d-57)
            d=48*i+23
            self.assertEqual(t.cell(d)[5:],(35*d+223,57*d+244))

    def test_step_profile(self):
        t=self.t
        for d in [20002,20024,10**10,10**70]:
            a,p,q,c,w,L,U=t.cell(d)
            for m in range(p-100,p+101):
                j=max(0,(m-p+2)//3)
                self.assertEqual(t.delta(m),L-16*(m-p)+81*j)
                self.assertEqual(t.delta(m)-t.delta(m-1),65 if m>p and (m-p)%3==1 else -16)
            self.assertEqual(t.delta(c),U-16*(c-q))

    def test_complete_sum(self):
        t=self.t
        for n in [t.START,675023749,675063748,675091254,10**9,10**10]:
            self.assertEqual(t.count(n),t.independent(n))
        self.assertEqual((t.count(10**12),t.count(10**12+1)),(197397852656,197397852657))

    def test_pair_neighbors(self):
        t=self.t
        for d in [20002,20006,10**8+17,10**31+1,10**94]:
            a,p,q,c,w,L,U=t.cell(d)
            for x in [t.Q(j,32) for j in range(33)]:
                j=max(1,int(x*w))
                n=t.select(t.prefix(d-1)+j)
                self.assertEqual(t.delta(n),L+33*j+32)
                self.assertEqual(t.delta(n)-t.delta(n-1),65)
                for m in (n,n-1):
                    v=(35+22*x)**2*t.Q(16*m,27)
                    self.assertTrue((t.delta(m)-470)**2<=v<=(t.delta(m)+470)**2)

    def test_exact_scaling(self):
        t=self.t
        for n in t.LENGTHS:
            for p in (0,1,6,12,81):
                k=t.scaled(n,p)
                self.assertTrue(16*n*k*k<=27*(10**p*t.delta(n))**2<16*n*(k+1)**2)
        self.assertEqual(t.display(10**12,12),'35.262601121804')

    def test_distribution_edges(self):
        t=self.t
        for n in [t.START,675023748,675023749,675063748,675091254]:
            prev=(0,0,0)
            for x in [t.Q(i,16) for i in range(17)]:
                curr=t.distribution(n,x)
                self.assertTrue(all(a<=b for a,b in zip(prev,curr)))
                self.assertEqual(curr[0],curr[1]+curr[2])
                prev=curr

    def test_cdf_bisection(self):
        t=self.t
        for n in [t.START,675023700,675054001,675063748,675120017]:
            for x in [t.Q(0),t.Q(1,5),t.Q(2,3),t.Q(1)]:
                end=t.distribution(n+30,x)
                start=t.distribution(n,x)
                direct=[0,0,0]
                for m in range(n+1,n+31):
                    if 27*t.delta(m)**2<=16*m*(35+22*x)**2:
                        direct[0]+=1
                        direct[2-(t.count(m)-t.count(m-1))]+=1
                self.assertEqual(tuple(b-a for a,b in zip(start,end)),tuple(direct))

    def test_threshold_examples(self):
        t=self.t
        self.assertEqual(t.distribution(10**9,0),(182,0,182))
        self.assertEqual(t.distribution(10**9,t.Q(1,2)),(162417356,32078249,130339107))
        self.assertEqual(t.distribution(10**9,1),(324923640,64177543,260746097))

    def test_uniform_rate(self):
        t=self.t
        for n in [2025000000,10**10]:
            for x in [t.Q(1,11),t.Q(1,2),t.Q(23,25)]:
                s=n-t.BASE
                c=t.count(n)
                for m,h,q in zip(t.distribution(n,x),[s,c,s-c],[152,160,184]):
                    self.assertLessEqual(16*n*(t.Q(m,h)-x)**2,27*q*q)

    def test_stored_tables(self):
        t=self.t
        self.assertEqual(len(t.LENGTHS),24)
        self.assertEqual(t.TABLE.read_bytes(),t.table().encode('ascii'))
        self.assertEqual(t.DISTRIBUTION.read_bytes(),t.cdf_table().encode('ascii'))

    def test_frequency_declarations(self):
        files=sorted((v.ROOT/'lean/WordBases').glob('FoldFrequency*.lean'))
        self.assertEqual(len(files),25)
        ns='WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency.'
        names=[]
        for file in files:
            source=file.read_text('utf8')
            self.assertIn('namespace '+ns[:-1],source)
            names.extend(ns+n for n in re.findall(r'^theorem +(\S+)',source,re.M))
        self.assertEqual((len(names),len(set(names))),(155,155))
        for tag in ['#check ','#print axioms ']:
            found=[s[len(tag):] for s in self.read('lean/Audit.lean').splitlines() if s.startswith(tag+ns)]
            self.assertEqual(sorted(found),sorted(names))
        for name in ['exact_card','nth_spec','inverse','trillion_count','sharp','finite_error',
                     'density_limit','uniform_law','simultaneous','joint_limit','limit_set']:
            self.assertIn(ns+name,names)
        self.assertIn('public import WordBases.FoldFrequencyTheorem',self.read('lean/WordBases.lean'))

    def test_frequency_reader(self):
        d=json.loads(self.read('evidence/frequency-browser.json'))
        self.assertEqual((d['offline'],d['protocol'],d['requests'],d['errors']),(True,'file:',[],[]))
        self.assertEqual([d[k] for k in ('links','rows','levels','probes','ranks','rejected')],[11,24,17,4096,1024,23])
        self.assertEqual((len(d['sizes']),d['layoutsPerSize']),(25,6))
        self.assertEqual(d['midpoint'],['Y ≤ 46',['162417356','32078249','130339107'],
                                         ['325000000','64196779','260803221']])

    def test_frequency_documentation(self):
        log=self.read('evidence/early-frequency.log')
        for item in ['-74 223 -57 244','432 6958','ranks 2712','210001 54',
                     '1000000000000 197397852656','1000000000000 5063170598826',
                     'All early-frequency checks passed']:
            self.assertIn(item,log)
        self.assertTrue((v.ROOT/'output/pdf/early-frequency.pdf').read_bytes().startswith(b'%PDF-'))
        for f in ['README.md','notes/REPLICATION.md','notes/early-frequency.md']:
            for label in ['early-frequency.pdf','frequency.html','early_frequency.py','16/81']:
                self.assertIn(label,self.read(f))


class CubicSwitches(unittest.TestCase):
    @staticmethod
    def read(path):
        return (v.ROOT/path).read_text(encoding='utf-8-sig')

    @classmethod
    def setUpClass(cls):
        import cubic_switches as t
        cls.t=t

    def test_inputs(self):
        t=self.t
        for fn,args in [(t.size,(0,)),(t.guaranteed,(1,)),(t.cube_root,(-1,)),
                        (t.side,(t.size(12)-1,12,1,2)),(t.side,(t.DEFAULT,3,-1,4)),
                        (t.quotient,(1,)),(t.gap,(7,0,2)),(t.gap,(6,1,4097)),
                        (t.count_range,(t.DEFAULT,0)),(t.bracket,(t.DEFAULT,1,0)),
                        (t.approximate,(-1,)),(t.candidate,(49,7))]:
            with self.assertRaises(ValueError):
                fn(*args)

    def test_cube_boundaries(self):
        t=self.t
        self.assertEqual(t.cube_root(0),0)
        for p in range(1,67):
            for k in [10**p,2**p-1,3**p+5]:
                for j in [-1,0,1]:
                    self.assertEqual(t.cube_root(k**3+j),k-(j<0))

    def test_inverse(self):
        t=self.t
        for k in [1,2,5,10,310,311,31248,10**60+71]:
            n=32768*(k+2)**3+1
            self.assertEqual(t.size(k),n)
            self.assertEqual(t.guaranteed(n-1),k-1)
            self.assertEqual(t.row(n),(n,32*(k+2),k,n,t.size(k+1)))
        self.assertEqual(t.guaranteed(t.DEFAULT),310)
        self.assertEqual(t.guaranteed(10**18+1),31248)

    def test_junctions(self):
        t=self.t
        for a in [-10**8,0,1,2,5]:
            self.assertLess(t.gap(a,1,1),0)
        self.assertLess(t.gap(54641016,10**7,1),0)
        self.assertGreater(t.gap(54641017,10**7,1),0)
        self.assertEqual(t.quotient(2),(27,4))
        prev=t.Q(27,4)
        for r in range(3,200):
            p,q=t.quotient(r)
            self.assertEqual(t.gap(17*p,17*q,r),0)
            self.assertGreaterEqual(t.Q(p,q)-prev,2)
            self.assertLessEqual(t.Q(p,q),3*(r+1))
            prev=t.Q(p,q)

    def test_brackets(self):
        t=self.t
        for r in [1,2,9,14,59,107,310]:
            n=t.size(r)
            a,b,d=t.bracket(n,r,5)
            signs=[t.side(n,r,i,d) for i in range(max(0,a-3),b+4)]
            self.assertEqual(signs,[-1]*min(4,a+1)+[0]*(b-a-1)+[1]*4)
            aa,bb,dd=t.bracket(n,r,15)
            self.assertTrue(a*dd<=aa*d<bb*d<=b*dd)
        self.assertEqual(t.bracket(t.DEFAULT,310),(290441731175,290600851176,10**16))

    def test_side(self):
        t=self.t
        for r in (2,3,7,100,310):
            n=t.size(r)
            g=t.Q(*t.quotient(r))
            a,b,d=t.bracket(n,r,9)
            for k in (0,a,a+1,(a+b)//2,b-1,b,d):
                z=t.Q(k,d)
                u=(n-1)*z*z-g
                e=51*(r+2)*z
                result=-1 if u<=-t.Q(1,2) or u < -e else 1 if u>=t.Q(1,2) or u>e else 0
                self.assertEqual(t.side(n,r,k,d),result)

    def test_plateau(self):
        t=self.t
        for k in [1,2,10,310]:
            n=t.size(k)
            lo,hi=0,10**12
            while hi-lo>1:
                m=(hi+lo)//2
                if t.gap(2*(n-1)*m*m-10**24,2*10**24,k)<0:
                    lo=m
                else:
                    hi=m
            self.assertEqual(t.count_range(n,t.Q(hi,10**12)),(k+2,k+2))
            self.assertEqual(t.count_range(n,t.Q(1)),(k+2,n))

    def test_near(self):
        t=self.t
        self.assertEqual(t.count_range(t.DEFAULT,t.Q(29,10**6)),(310,311))
        self.assertEqual(t.count_range(t.DEFAULT,t.Q(58027,2*10**9)),(311,311))
        self.assertEqual(t.count_range(t.DEFAULT,t.Q(58027,2*10**9),256),(258,t.DEFAULT))
        self.assertEqual(t.count_range(8,t.Q(1,10)),(2,8))
        self.assertEqual(t.count_range(2,t.Q(1,3)),(2,2))

    def test_transfer_closed(self):
        t=self.t
        for n in [2,3,4,8,90001,10**90]:
            for a,b,u in [(2,3,1),(7,9,2)]:
                self.assertEqual(t.transfer(n,[(0,2*n)],a,b,u)[0],a*a)
                self.assertEqual(t.transfer(n,[(0,1),(n-1,2*n-1)],a,b,u)[0],2*a**3*b*u)
                self.assertEqual(t.transfer(n,[(0,n),(n-1,n)],a,b,u)[0],
                                 2*(a*b*u)**2+(n-1)*a**4)
            self.assertEqual(t.transfer(n,[(0,2*n-1)],1,1)[0],0)

    def test_transfer_invalid(self):
        t=self.t
        for sites in [[(-1,2)],[(1,2),(1,2)],[(1,1),(0,3)],[(2,4)],[(0,0)]]:
            with self.assertRaises(ValueError):
                t.transfer(2,sites,1,1)
        for a,b,u in [(0,1,1),(1,0,1),(1,2,3)]:
            with self.assertRaises(ValueError):
                t.transfer(2,[(1,4)],a,b,u)

    def test_reversal(self):
        t=self.t
        for r in range(2,23):
            for n in [r*r+1,10**15+r]:
                w=t.candidate(n,r)
                rev=[(n-1-i,v0) for i,v0 in reversed(w)]
                for u in (1,2):
                    self.assertEqual(t.transfer(n,w,3,5,u)[0],t.transfer(n,rev,3,5,u)[0])

    def test_witness(self):
        t=self.t
        for r in [2,3,4,15,60,310]:
            n=t.DEFAULT
            w=t.candidate(n,r)
            self.assertEqual(len(w),r+1)
            self.assertEqual(sum(c for _,c in w),2*n)
            self.assertTrue(all(a<b for (a,_),(b,_) in zip(w,w[1:])))
            a,_,b=t.bracket(n,r)
            z=t.Q(a,b)
            q=t.pattern_audit(n,r,z)
            self.assertEqual(q[:4],(r,r+1,z.numerator,z.denominator))
            self.assertGreaterEqual(t.Q(q[5]),1)

    def test_reweight(self):
        t=self.t
        for r in range(2,19):
            n=10**14+19
            w=t.candidate(n,r)
            z=t.Q(3,7)
            self.assertEqual(t.score(n,w,z,2)[0],4**len(w)*t.score(n,w,z/2)[0])
            self.assertEqual(t.transfer(n,w,9,21)[0],3**(2*len(w))*t.transfer(n,w,3,7)[0])

    def test_exact_small(self):
        self.assertEqual(self.t.small_direct(6),(24276,4873,14619))

    def test_floors(self):
        t=self.t
        for k in [1,5,12,42]:
            for a,b in [(1,3),(0,5),(10**80+7,10**42),(1,10**72)]:
                x=t.Q(a,b)
                v0=t.Q(t.approximate(x,k))
                self.assertTrue(v0<=x<v0+t.Q(1,10**k))

    def test_lengths_table(self):
        t=self.t
        lines=self.read('evidence/cubic-lengths.csv').splitlines()
        self.assertEqual(len(lines),25)
        self.assertEqual(lines[1:],[','.join(map(str,t.row(n))) for n in t.LENGTHS])

    def test_switch_table(self):
        t=self.t
        lines=self.read('evidence/cubic-switches.csv').splitlines()
        self.assertEqual(len(lines),23)
        self.assertEqual(lines[1:],[','.join(map(str,t.certificate(t.DEFAULT,r))) for r in t.RANKS])

    def test_growing_declarations(self):
        files=sorted((v.ROOT/'lean/WordBases').glob('FoldGrowing*.lean'))
        self.assertEqual(len(files),28)
        ns='WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.'
        names=[]
        for file in files:
            source=file.read_text('utf8')
            self.assertIn('namespace '+ns[:-1],source)
            names.extend(ns+n for n in re.findall(r'^theorem +(\S+)',source,re.M))
        self.assertEqual((len(names),len(set(names))),(135,135))
        for tag in ['#check ','#print axioms ']:
            found=[s[len(tag):] for s in self.read('lean/Audit.lean').splitlines() if s.startswith(tag+ns) and not s.startswith(tag+ns+'Advance.')]
            self.assertEqual(sorted(found),sorted(names))
        for name in ['cubic_segment','cubic_rate','cubic_location','growing_prefix','from_length',
                     'guaranteed_iff','trillion_segment','trillion_only','uniform_scaled','count_at']:
            self.assertIn(ns+name,names)
        self.assertIn('public import WordBases.FoldGrowingTheorem',self.read('lean/WordBases.lean'))

    def test_cubic_reader(self):
        d=json.loads(self.read('evidence/cubic-browser.json'))
        self.assertEqual((d['offline'],d['protocol'],d['requests'],d['errors']),(True,'file:',[],[]))
        self.assertEqual([d[k] for k in ('links','lengths','intervals','probes','brackets','slider','rejected')],
                         [12,24,22,4096,262,1001,32])
        self.assertEqual((len(d['sizes']),d['layoutsPerSize']),(29,6))
        self.assertEqual(d['bounds'],['310..310','310..311','311..311','311..1000000000001',
                                      '312..1000000000001','312..312'])

    def test_cubic_documentation(self):
        log=self.read('evidence/cubic-switches.log')
        for item in ['Inverse probes 4096','left witnesses 512','1140574 145078 435234',
                     '310 290441731175 290600851176','29/1000000 310 311','All cubic-switch checks passed']:
            self.assertIn(item,log)
        self.assertTrue((v.ROOT/'output/pdf/cubic-switches.pdf').read_bytes().startswith(b'%PDF-'))
        for f in ['README.md','notes/REPLICATION.md','notes/cubic-switches.md']:
            for label in ['cubic-switches.pdf','cubic.html','cubic_switches.py','310']:
                self.assertIn(label,self.read(f))


class TwoGridPoints(unittest.TestCase):
    @staticmethod
    def read(path):
        return (v.ROOT/path).read_text(encoding='utf-8-sig')

    @classmethod
    def setUpClass(cls):
        import two_grid_points as t
        cls.t=t

    def test_grid_domains(self):
        t=self.t
        for f,a in [(t.fifth,(-1,)),(t.prefix,(1,)),(t.prefix,(10,0)),(t.prefix,(10,1.0)),
                    (t.count,(-1,)),(t.nth,(0,)),(t.nth,(True,)),(t.blocks,(67499,)),
                    (t.sign,(t.START,2,-1,2)),(t.bracket,(t.START,2,0)),
                    (t.validate,(t.DEFAULT,1)),(t.validate,(t.MAX_N,4097)),
                    (t.validate,(t.old.size(5)-1,5)),(t.local_sites,(t.DEFAULT,2,0)),
                    (t.discrepancy,(t.START-1,)),(t.discrepancy,(t.START,241)),
                    (t.witness,(-27,1)),(t.witness,(81,0))]:
            with self.assertRaises(ValueError):
                f(*a)

    def test_grid_fifths(self):
        t=self.t
        self.assertEqual(t.fifth(0),0)
        for r in (1,3,15,4097,10**80+31):
            self.assertEqual([t.fifth(r**5+i) for i in (-1,0,1)],[r-1,r,r])

    def test_grid_precisions(self):
        t=self.t
        for k in (2,3,50,512,10**24):
            for a,b in [(2,1),(1,10),(7,4)]:
                n=max(t.old.size(k),1+(192*(k+2)**5*b*b+a*a-1)//(a*a))
                self.assertEqual(t.prefix(n,t.Q(a,b)),k)
                self.assertLess(t.prefix(n-1,t.Q(a,b)),k)

    def test_grid_bracket_equality(self):
        t=self.t
        # Choose an exact endpoint at 1/b for each of the two equations.
        b=20000
        for s in (1,-1):
            n=27*b*b//4-4*b-s*t.width(2)+1
            self.assertEqual(t.sign(n,2,1,b),0)
            l,h,d=t.bracket(n,2,b)
            self.assertEqual((l,h,d),(0,2,b))

    def test_grid_advance_boundary(self):
        t=self.t
        self.assertEqual((t.old.guaranteed(t.DEFAULT),t.prefix(t.DEFAULT)),(310,113))
        for r in (113,114):
            self.assertEqual(48*(r+2)**5<t.DEFAULT,r==113)

    def test_grid_resolution(self):
        t=self.t
        z=t.Q(29,10**6)
        self.assertEqual(t.old.count_range(t.DEFAULT,z),(310,311))
        self.assertEqual(t.local_sites(t.DEFAULT,309,z),(310,310))
        self.assertEqual(t.bracket(t.DEFAULT,309),(290052844039,290053264854,10**16))
        self.assertEqual(t.bracket(t.DEFAULT,310),(290521048178,290521472386,10**16))

    def test_grid_large_rank(self):
        t=self.t
        r=t.MAX_RANK
        n=t.old.size(r)
        a,b,d=t.bracket(n,r)
        self.assertEqual([t.local_sites(n,r,t.Q(j,d)) for j in (a,b)],
                         [(r+1,r+1),(r+2,r+2)])

    def test_grid_four_queries(self):
        t=self.t
        self.assertEqual(t.mesh(t.DEFAULT,50),(11716270,True,11716269,11716269,11716270))
        actual=[t.local_sites(t.DEFAULT,50,t.Q(j,t.DEFAULT-1))
                for j in range(11716268,11716272)]
        self.assertEqual(actual,[(51,51),(52,52),(52,52),(52,52)])

    def test_grid_unresolved(self):
        t=self.t
        r,lo,hi,d,m,sep,a,b,end,low,high=t.grid(t.DEFAULT,32)
        self.assertEqual((sep,low,high),(0,1,2))
        self.assertEqual(t.local_sites(t.DEFAULT,r,t.Q(a,t.DEFAULT-1)),(33,34))
        self.assertEqual(t.local_sites(t.DEFAULT,r,t.Q(b,t.DEFAULT-1)),(34,34))

    def test_grid_below_start(self):
        t=self.t
        self.assertEqual([t.count(n) for n in (0,1,t.START-1,t.START)],[0]*4)
        self.assertEqual(t.nth(1),t.START+1)

    def test_grid_open_square(self):
        t=self.t
        for k in (2500,2501,10**40):
            n=108*k*k+1
            self.assertEqual(t.mesh(n,2),(27*k,False,27*k-2,27*k-2,27*k-1))
            self.assertEqual(t.count(n),62*(k-2500))
            self.assertEqual(t.discrepancy(n),0)

    def test_grid_cut_at_65(self):
        t=self.t
        n=675040004
        self.assertEqual(t.length(n)[1:7],(67502,65,67500,67502,3,7))
        self.assertGreater(t.four.sign_at(n,67500,n-1),0)
        self.assertLess(t.four.sign_at(n+1,67500,n),0)

    def test_grid_early_rows(self):
        t=self.t
        self.assertEqual([t.nth(i) for i in range(1,8)],
            [675000002,675000003,675020002,675020003,675040002,675040003,675040004])
        self.assertEqual([t.nth(i) for i in (62,63)],[675520103,675540110])

    def test_grid_period(self):
        t=self.t
        for i in range(108):
            a,b=t.blocks(t.FIRST+i)
            self.assertEqual(b-a,t.PREFIX[i%27+1]-t.PREFIX[i%27])
            self.assertTrue(2<=b-a<=3)
            self.assertLess(b,t.blocks(t.FIRST+i+1)[0])
        self.assertEqual(t.PREFIX[-1],62)

    def test_grid_step(self):
        t=self.t
        for m in (t.FIRST,67502,90000,10**52):
            a,b=t.blocks(m)
            self.assertEqual([t.count(n)-t.count(n-1) for n in range(a,b+2)],
                             [0]+[1]*(b-a)+[0])

    def test_grid_constant_interval(self):
        t=self.t
        for m in range(t.FIRST,t.FIRST+54):
            a,b=t.blocks(m)[1],t.blocks(m+1)[0]
            self.assertEqual(t.count(a),t.count(b))
            self.assertEqual(t.count(a),t.count((a+b)//2))

    def test_grid_trillion(self):
        t=self.t
        self.assertEqual(t.count(10**12),5810954)
        self.assertEqual(t.nth(10**12),28095742320404421082979)
        self.assertEqual(t.length(10**12)[7:9],(999999837303,1000000607102))

    def test_grid_inverse_all_offsets(self):
        t=self.t
        for cycle in (0,1,41,10**45):
            for k in range(62*cycle+1,62*cycle+63):
                n=t.nth(k)
                self.assertEqual([t.count(n-1),t.count(n)],[k-1,k])
                self.assertEqual(t.mesh(n,2)[4]-t.mesh(n,2)[2],2)

    def test_grid_coverage(self):
        t=self.t
        for n in t.LENGTHS:
            c=t.count(n)
            self.assertTrue(c==0 or t.nth(c)<=n)
            self.assertLess(n,t.nth(c+1))
            self.assertEqual(t.count(t.nth(c+1)-1),c)

    def test_grid_remainders(self):
        t=self.t
        values=[27*c-62*i for i,c in enumerate(t.PREFIX[:-1])]
        self.assertEqual((min(values),max(values)),(-26,18))
        self.assertEqual((values[10],values[18]),(-26,18))
        self.assertEqual(len(set(values)),27)

    def test_grid_return_targets(self):
        t=self.t
        for x in (-26,-9,t.Q(123,10),18,36,t.Q(3601,100),80):
            n,m=t.witness(x,10**18)
            self.assertGreaterEqual(n,10**18)
            self.assertEqual(m%27,9 if x<=36 else 17)
            self.assertLess(abs(t.Q(t.discrepancy(n,24),10**24)-x),t.Q(1,10**14))

    def test_grid_discrepancy_floor(self):
        t=self.t
        for n in (t.START,675020001,10**12,10**200):
            for digits in (0,6,30):
                scale=10**digits
                k=t.discrepancy(n,digits)
                p=27*(t.count(n)+155000)*scale-k
                self.assertTrue((p-1)**2<27*(n-1)*(31*scale)**2<=p*p)
        self.assertEqual(t.discrepancy(675020001,0),-8)

    def test_grid_order(self):
        t=self.t
        for n in (10**10,10**18+1,10**100):
            self.assertLessEqual(n,t.count(n)**2)
            self.assertLessEqual(t.count(n)**2,36*n)

    def test_grid_score_audit(self):
        t=self.t
        for n in (t.START,t.START+1,675040004,10**12):
            m,_,i,_,end=t.mesh(n,2)
            for j in range(m-3,m+1):
                words=t.four.independent(n,j,n-1)
                self.assertEqual({len(w) for w in words},{3+(j>=i)})

    def test_grid_switch_csv(self):
        t=self.t
        lines=self.read('evidence/grid-switches.csv').splitlines()
        self.assertEqual(len(lines),25)
        self.assertEqual(lines[1:],[','.join(map(str,t.grid(t.DEFAULT,r))) for r in t.RANKS])

    def test_grid_length_csv(self):
        t=self.t
        lines=self.read('evidence/grid-lengths.csv').splitlines()
        self.assertEqual(len(lines),25)
        self.assertEqual(lines[1:],[','.join(map(str,t.length(n))) for n in t.LENGTHS])

    def test_grid_ordinal_csv(self):
        t=self.t
        lines=self.read('evidence/grid-ordinals.csv').splitlines()
        self.assertEqual(len(lines),24)
        self.assertEqual(lines[1:],[','.join(map(str,t.ordinal(k))) for k in t.ORDINALS])

    def test_grid_declarations(self):
        files=sorted((v.ROOT/'lean/WordBases').glob('FoldAdvance*.lean'))
        self.assertEqual(len(files),51)
        ns='WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.'
        names=[]
        for file in files:
            source=file.read_text('utf8')
            self.assertIn('namespace '+ns[:-1],source)
            names.extend(ns+n for n in re.findall(r'^theorem +(\S+)',source,re.M))
        self.assertEqual((len(names),len(set(names))),(202,202))
        for tag in ['#check ','#print axioms ']:
            found=[s[len(tag):] for s in self.read('lean/Audit.lean').splitlines() if s.startswith(tag+ns) and not s.startswith(tag+ns+'Mixture.')]
            self.assertEqual(sorted(found),sorted(names))
        for name in ['relative','growing_advance','uniform_limit','early_prefix','simultaneous_mesh',
                     'fixed_order','second_grid','inverse3','limit_set','trillion_310','fifty_gap']:
            self.assertIn(ns+name,names)
        self.assertIn('public import WordBases.FoldAdvanceTheorem',self.read('lean/WordBases.lean'))

    def test_grid_reader(self):
        d=json.loads(self.read('evidence/grid-browser.json'))
        self.assertEqual((d['protocol'],d['offline'],d['requests'],d['errors']),('file:',True,[],[]))
        self.assertEqual([d[k] for k in ('links','lengths','intervals','ordinals','probes','brackets',
                         'cells','trials','triples','rejected','layoutsPerSize')],
                         [12,24,24,23,4096,261,27,32768,2,32,8])
        self.assertEqual(len(set(d['sizes'])),32)
        self.assertEqual([a[0] for a in d['tiles']],[str(j)+'/1000000000000' for j in range(11716268,11716272)])

    def test_grid_docs(self):
        log=self.read('evidence/two-grid-points.log')
        for item in ['65536 262144 9','5810954 28095742320404421082979','4096 3183',
                     '29/1000000 310 310','All two-grid-point checks passed']:
            self.assertIn(item,log)
        self.assertTrue((v.ROOT/'output/pdf/two-grid-points.pdf').read_bytes().startswith(b'%PDF-'))
        for f in ['README.md','notes/REPLICATION.md','notes/two-grid-points.md']:
            for label in ['two-grid-points.pdf','grid.html','two_grid_points.py','310']:
                self.assertIn(label,self.read(f))


class CountPrediction(unittest.TestCase):
    @staticmethod
    def read(path):
        return (v.ROOT/path).read_text(encoding='utf-8-sig')

    @classmethod
    def setUpClass(cls):
        import count_prediction as t
        cls.t=t

    def test_predict_domains(self):
        t=self.t
        for fn,args in [(t.nearest,(True,)),(t.nearest,(t.START-1,)),(t.histogram,(t.LIMIT+1,)),
                (t.success,(0.5,)),(t.below,(t.START,False)),(t.clash,(0,)),(t.clash,(63,)),
                (t.clash,(True,)),(t.log_unit,(3,1)),(t.log_unit,(0,0)),(t.log_unit,(1,2)),
                (t.floor_sum,(2,0,1,4)),(t.floor_sum,(-1,1,3,4)),(t.harmonic_range,(t.FIRST-1,))]:
            with self.assertRaises(ValueError):
                fn(*args)

    def test_predict_labels(self):
        t=self.t
        self.assertEqual(sorted(t.E),sorted(-8-x for x in t.E))
        self.assertEqual((sum(t.E),len(set(t.E)),min(t.E),max(t.E)),(-108,27,-26,18))
        for i,d in enumerate(t.JUMPS):
            self.assertEqual(t.E[(i+1)%27]-t.E[i],27*d-62)

    def test_predict_law_edges(self):
        t=self.t
        self.assertEqual([t.law(x) for x in [-26,-25,18,27,36,79,80]],
                         [0,t.Q(1,1674),t.Q(11,31),t.Q(1,2),t.Q(20,31),t.Q(1673,1674),1])
        for x in t.CUTS:
            self.assertEqual(t.law(x)+t.law(54-x),1)

    def test_predict_law_segments(self):
        t=self.t
        for x in range(-28,82):
            d=sum(1 for e in t.E if e<=x<e+62)
            self.assertEqual(t.law(x+1)-t.law(x),t.Q(d,1674))
            self.assertEqual(2*t.law(x+t.Q(1,2)),t.law(x)+t.law(x+1))

    def test_predict_peak(self):
        t=self.t
        for x in (t.Q(17,18),1,t.Q(19,18)):
            self.assertEqual(t.success(x),t.Q(40,93))
        for eps in (t.Q(1,10**100),t.Q(1,180),1):
            self.assertLess(t.success(t.Q(17,18)-eps),t.BEST)
            self.assertLess(t.success(t.Q(19,18)+eps),t.BEST)

    def test_predict_signed_limits(self):
        t=self.t
        self.assertEqual([t.success(x)*3348 for x in range(-2,5)],[0,53,901,1440,901,53,0])
        for z in t.SHIFTS:
            self.assertEqual(t.success(z),t.success(2-z))
            self.assertEqual(sum(t.success(z+i) for i in range(-6,7)),1)

    def test_predict_first_lengths(self):
        t=self.t
        self.assertEqual(t.hits(t.START),(t.START,0,1,1,0,1,0,0,0,0,0))
        self.assertEqual(t.hits(t.START+2),(t.START+2,2,1,3,0,1,1,1,0,999770,999771))
        self.assertEqual([t.compare(t.START,x) for x in (-1,0,1,10**90)],[1,0,-1,-1])

    def test_predict_half_integer(self):
        t=self.t
        for u in [*range(15000,15018),10**80-1]:
            n=1+3*u*u
            val=t.Q(31*u,3)-155000
            for w in (-5,0,6):
                z=w+t.Q(1,2)-val
                self.assertEqual([t.nearest(n,z,d) for d in (False,True)],[w+1,w])
                for sign in (-1,1):
                    x=z+t.Q(sign,10**120)
                    self.assertEqual([t.nearest(n,x,d) for d in (False,True)],[w+int(sign>0)]*2)

    def test_predict_rational_atoms(self):
        t=self.t
        for u in [*range(15000,15024),10**90+1]:
            n=1+3*u*u
            x=t.ATOM[u%6]
            self.assertEqual(27*(t.grid.count(n)+155000)-279*u,x)
            self.assertEqual(t.compare(n,x),0)
            self.assertLess(t.compare(n,x+t.Q(1,10**120)),0)
            self.assertGreater(t.compare(n,x-t.Q(1,10**120)),0)

    def test_predict_atom_totals(self):
        t=self.t
        for n in t.LENGTHS:
            self.assertEqual(sum(t.equal(n,x) for x in set(t.ATOM)),t.isqrt((n-1)//3)-14999)
            self.assertEqual(t.equal(n,t.Q(27,2)),0)
        self.assertEqual(t.rational_row(18),(18,t.Q(11,31),354600032037,187450))

    def test_predict_strict_support(self):
        t=self.t
        for n in t.LENGTHS:
            for x in (-100,-26,80,81):
                self.assertEqual(t.below(n,x),(n-t.START+1)*int(x>=80))
                self.assertEqual(t.equal(n,x),0)

    def test_predict_floors(self):
        t=self.t
        for m in (1,2,13,4087,10**100+3):
            for a in (-3*m-1,-m,0,m-1,m,11*m+4):
                for b in (-2*m-1,0,m,21*m+3):
                    self.assertEqual(t.floor_sum(141,m,a,b),sum((a*i+b)//m for i in range(141)))

    def test_predict_early_corrections(self):
        t=self.t
        for i in range(27):
            j=2500+i
            for a in range(1,t.JUMPS[i]):
                for b in (a,t.JUMPS[i]):
                    ref=t.E[i]+27*b
                    for x in (ref,ref-t.Q(1,2000),ref-t.Q(1,10**60)):
                        actual=0
                        for k in range(7):
                            n=t.grid.blocks(27*(j+k)+i)[0]+a
                            actual+=t.compare(n,x-27*(b-a))<0
                        self.assertEqual(t.early(i,a,j,7,x,b),actual)

    def test_predict_column_identity(self):
        t=self.t
        for i in range(27):
            for j in (2500,10**65):
                x=t.Q(62*i-204,19)
                ns=[27*(j+k)+i for k in range(8)]
                self.assertEqual(t.column(i,j,8,x),
                    sum(t.tail(m,t.grid.blocks(m+1)[0],x) for m in ns))

    def test_predict_incomplete_tails(self):
        t=self.t
        for m in (t.FIRST,t.FIRST+2,10**71+96):
            a,b=t.grid.blocks(m)
            for x in (-26,0,18,t.Q(81,2),80):
                for n in (a,a+1,b-1,b,b+1,b+31):
                    self.assertEqual(t.tail(m,n,x),sum(t.compare(k,x)<0 for k in range(a+1,n+1)))

    def test_predict_differences(self):
        t=self.t
        for n in t.LENGTHS[1:]:
            for x in (0,18,t.Q(-27,2),t.Q(627,11)):
                self.assertEqual(t.below(n,x)-t.below(n-1,x),int(t.compare(n,x)<0))

    def test_predict_direct_bins(self):
        t=self.t
        for n in (t.START,t.START+3,675580128,10**9):
            self.assertEqual(t.direct_counts(n),list(t.hits(n)[4:9]))

    def test_predict_rounding_conventions(self):
        t=self.t
        for n in (t.START,675580127,10**13+197):
            for z in (-7,t.Q(1,6),t.Q(1,2),t.Q(19,18),t.Q(3,2),123):
                up,down=[t.histogram(n,z,d) for d in (False,True)]
                self.assertEqual(sum(up.values()),n-t.START+1)
                for w in up:
                    x=27*(z+w)+t.Q(27,2)
                    self.assertEqual(up[w]-down[w],t.equal(n,x)-t.equal(n,x-27))

    def test_predict_finite_gain(self):
        t=self.t
        self.assertEqual(t.shift_row(t.Q(35,36))[3]-t.shift_row(1)[3],48142)
        self.assertEqual(t.shift_row(t.Q(1,6))[3:],(319379235223,319379047773))

    def test_predict_one_trillion(self):
        t=self.t
        self.assertEqual(t.hits(10**12),(10**12,5810954,5810954,999325000000,
            15819561576,268934875675,429819482263,268932193126,15818887360,
            6560623368374,6560623369375))

    def test_predict_log(self):
        t=self.t
        self.assertEqual(t.log_unit(1,1),(0,0))
        # A slower series on a different scale bounds the same logarithm.
        for a,b in [(2,1),(17,10),(32,31),(10**50+1,10**50)]:
            x=t.Q(a-b,a+b)
            lo=sum(2*x**k/k for k in range(1,81,2))
            hi=lo+2*x**81/(81*(1-x*x))
            l,h=t.log_unit(a,b)
            self.assertTrue(l<=lo<=hi<=h)

    def test_predict_harmonic(self):
        t=self.t
        for m in (t.FIRST,t.FIRST+1,t.FIRST+2,t.FIRST+390):
            l,h=t.harmonic_range(m)
            self.assertTrue(l<=sum(t.Q(1,i) for i in range(t.FIRST,m))<=h)
        for r in (1,11,173):
            m=t.FIRST<<r
            a,b=t.harmonic_range(m)
            l,h=t.harmonic_range(m+1)
            self.assertTrue(a+t.Q(1,m)<=h and l<=b+t.Q(1,m))

    def test_predict_ticks(self):
        t=self.t
        for n in t.LENGTHS:
            u=t.tick(n)+155000*t.SCALE
            a=27*(n-1)*(31*t.SCALE)**2
            self.assertTrue((27*u)**2<=a<(27*(u+1))**2)

    def test_predict_cost_enclosures(self):
        t=self.t
        for m in (t.FIRST,t.FIRST+1,t.FIRST+2,t.FIRST+165):
            a,b=t.grid.blocks(m)
            for n in (a,a+1,b-1,b,b+1,t.grid.blocks(m+1)[0]-1):
                l,h=t.variation_range(n)
                x,y=t.direct_variation(n)
                self.assertTrue(l<=x<=y<=h)

    def test_predict_cost_width(self):
        t=self.t
        for n in t.LENGTHS:
            l,h=t.variation_range(n)
            a,b=t.scaled_cost(n)
            self.assertTrue(0<=a<=l*10**6<=h*10**6<=b<=a+1002)

    def test_predict_period_witnesses(self):
        t=self.t
        for p in range(1,62):
            _,i,j,a,b,r,n=t.clash(p)
            self.assertEqual((a%p,b%p),(r,r))
            self.assertIn(a%62,t.BITS)
            self.assertNotIn(b%62,t.BITS)
            self.assertEqual(n,t.grid.blocks(t.FIRST+max(i,j))[1])
        self.assertIsNone(t.clash(62))

    def test_predict_last_conflict(self):
        t=self.t
        self.assertEqual(max(t.clash(p)[6] for p in range(1,62)),675580128)
        self.assertEqual(t.clash(46)[3:],(22,68,22,675580128))
        self.assertEqual(next(k for k in range(69) if (k%62 in t.BITS)!=(k%46 in t.BITS)),68)
        self.assertEqual([t.grid.count(n) for n in (675580127,675580128)],[68,69])

    def test_predict_period_multiples(self):
        t=self.t
        for p in [*range(1,125),62*10**100,62*10**100+59]:
            self.assertEqual(any(p*i%62 in (6,31) for i in range(1,32)),p%62!=0)
            self.assertEqual(all((i%62 in t.BITS)==((i+p)%62 in t.BITS) for i in range(62)),p%62==0)

    def test_predict_rises(self):
        t=self.t
        for i in range(108):
            a,b=t.grid.blocks(t.FIRST+i)
            k=t.grid.count(a)
            self.assertIn(k%62,t.BITS)
            for c in range(k+1,t.grid.count(b)):
                self.assertNotIn(c%62,t.BITS)

    def test_predict_length_csv(self):
        t=self.t
        lines=self.read('evidence/predict-lengths.csv').splitlines()
        self.assertEqual(len(lines),26)
        self.assertEqual(lines[1:],[','.join(map(str,t.hits(n))) for n in t.LENGTHS])

    def test_predict_cut_csv(self):
        t=self.t
        lines=self.read('evidence/predict-cuts.csv').splitlines()
        self.assertEqual(len(lines),61)
        self.assertEqual(lines[1:],[','.join(map(str,t.rational_row(x))) for x in t.CUTS])

    def test_predict_shift_csv(self):
        t=self.t
        lines=self.read('evidence/predict-shifts.csv').splitlines()
        self.assertEqual(len(lines),23)
        self.assertEqual(lines[1:],[','.join(map(str,t.shift_row(x))) for x in t.SHIFTS])

    def test_predict_period_csv(self):
        t=self.t
        lines=self.read('evidence/predict-periods.csv').splitlines()
        self.assertEqual(len(lines),62)
        self.assertEqual(lines[1:],[','.join(map(str,t.clash(p))) for p in range(1,62)])

    def test_predict_declarations(self):
        files=sorted((v.ROOT/'lean/WordBases').glob('FoldMixture*.lean'))
        self.assertEqual(len(files),64)
        ns='WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture.'
        names=[]
        for file in files:
            source=file.read_text('utf8')
            self.assertIn('namespace '+ns[:-1],source)
            names.extend(ns+n for n in re.findall(r'^theorem +(\S+)',source,re.M))
            self.assertNotRegex(source,r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b')
        self.assertEqual((len(names),len(set(names))),(309,309))
        for tag in ['#check ','#print axioms ']:
            found=[s[len(tag):] for s in self.read('lean/Audit.lean').splitlines() if s.startswith(tag+ns)]
            self.assertEqual(sorted(found),sorted(names))
        for name in ['distribution','optimal_corrections','best_monotone','adaptive_cost','least_cost',
                     'expansion','unique_rule','period_threshold','directions_fit','sharp_cdf']:
            self.assertIn(ns+name,names)
        self.assertIn('public import WordBases.FoldMixtureTheorem',self.read('lean/WordBases.lean'))

    def test_predict_reader(self):
        d=json.loads(self.read('evidence/predict-browser.json'))
        self.assertEqual((d['protocol'],d['offline'],d['requests'],d['errors']),('file:',True,[],[]))
        self.assertEqual([d[k] for k in ('links','lengths','shifts','cuts','periods','roots','floors',
                         'differences','histograms','rejected','layoutsPerSize')],
                         [10,25,22,60,61,2048,2048,533,1024,32,8])
        self.assertEqual(len(set(d['sizes'])),32)

    def test_predict_docs(self):
        log=self.read('evidence/count-prediction.log')
        for item in ['61 22 68 675580128','4096 864 5277','4096 5400000 1024','5810955',
                     '2530576 6560623368908 6560623368909','All count-prediction checks passed']:
            self.assertIn(item,log)
        self.assertTrue((v.ROOT/'output/pdf/count-prediction.pdf').read_bytes().startswith(b'%PDF-'))
        for f in ['README.md','notes/REPLICATION.md','notes/count-prediction.md']:
            for label in ['count-prediction.pdf','predict.html','count_prediction.py','40/93','675,580,128']:
                self.assertIn(label,self.read(f))


if __name__=='__main__':
    unittest.main(verbosity=2)
