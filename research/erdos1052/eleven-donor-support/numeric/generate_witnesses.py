"""Emit sparse potential tables and explicit natural witness triples.

Tags follow the root agent's agreed checker interface:
0 live; 1 proper composite divisor; 2 absent vertex; 3 absent prime factor;
4 smaller ordinary prime predecessor; 5 repeated ordinary prime factor;
6 ordinary factor already spent by a known owner; 7 ternary budget excess;
8 prohibited successor factor (noSupplier).

Derived absences form a decreasing DAG: a tag-3 dependency is an ordinary
prime divisor of v+1 and is strictly smaller than v. Only this small DAG,
not the exploratory admissibility sieve, is required by the Lean proof.
"""
from pathlib import Path
from fractions import Fraction as Q
import json
import sys
import compact_certificate as cc

HERE=Path(__file__).resolve().parent
DEST=HERE/'certificates'
DEST.mkdir(exist_ok=True)
w=cc.w

standard=json.loads((HERE/'compact_fixed_rho.json').read_text())
variant=json.loads((HERE/'rho_variants_71.json').read_text())
chosen=[r for r in standard if r['case'] not in
        {'seeded_missing_71','donor29_missing_127'}]
chosen += [next(r for r in variant if r['rho']=='199/200')]
chosen.sort(key=lambda r: next((i for i,c in enumerate(w.cases) if c[0]==r['case']),100))
index=[]

for row in chosen:
    name=row['case']; args=row['arguments']; g=w.build(**args)
    rho=Q(row['rho'])
    table={r['p']:Q(r['beta']) for r in row['table']}
    root_candidates=(5,11,23,31,47,53,71,127,8191)
    if rho==Q(199,200):root_candidates=(5,11,23,31,47,53,71,127,191,8191)
    base_absent=set(g['forbidden'])
    if g['min_five_donor']:
        base_absent.update(p for p in w.primes
                           if p<g['min_five_donor'] and (p+1)%5==0)
    derived={}

    def beta(p):
        return table.get(p,(Q(2*p+2,2*p-1) if p%3==2 else w.B(p))*rho**w.v3(p+1))

    def direct_absence(p):
        if p in base_absent:return (2,p,0)
        if w.spf[p]!=p:return (1,w.spf[p],0)
        fs=w.factors(p+1)
        ordinary=sorted(r for r in fs if r not in (2,3))
        for r in ordinary:
            if r in base_absent:return (3,r,0)
        for r in ordinary:
            if fs[r]>=2:return (5,r,0)
        for r in ordinary:
            if r in g['owners'] and g['owners'][r]!=p:return (6,r,g['owners'][r])
        if p not in g['known'] and fs.get(3,0)>7-g['spent3']:
            return (7,8-g['spent3'],0)
        for r in ordinary:
            if r in g['no_supplier']:return (8,r,0)
        return None

    def prove_absent(p):
        if p in base_absent:return
        if p in derived:return
        reason=direct_absence(p)
        if reason is None:
            for r in sorted(w.factors(p+1)):
                if r not in (2,3) and r not in g['valid']:
                    assert r<p
                    prove_absent(r)
                    reason=(3,r,0);break
        assert reason is not None,('no absence reason',name,p)
        derived[p]=reason

    all_live=set(); tag_counts={str(i):0 for i in range(9)}
    edges=[]
    for t in row['table']:
        c=t['p']; wc=w.alpha(c)*rho**w.v3(c+1)
        assert wc<=table[c]
        dflt=(Q(2*c+2,2*c-1) if c%3==2 else w.B(c))*rho**w.v3(c+1)
        assert table[c]<=dflt
        if c in g['no_supplier']:
            assert table[c]==wc
            edges.append(dict(c=c,mode='no_supplier',rows=[],allowed=[]));continue
        if c in g['owners']:
            owner=g['owners'][c]
            if g['parent'][owner]==c:assert wc*beta(owner)<=table[c]
            edges.append(dict(c=c,mode='spent_owner',owner=owner,
                              selected_predecessor=g['parent'][owner],rows=[],allowed=[owner]));continue
        K=t['tail_vertex_lower_bound']
        assert K and K>=2 and wc*w.B(K)<=table[c]
        rows=[];allowed=[]
        for k in range(1,K//(2*c)+1):
            p=2*k*c-1
            assert p<K
            fs=w.factors(p+1)
            ordinary=sorted(r for r in fs if r not in (2,3))
            reason=None
            if w.spf[p]!=p:reason=(1,w.spf[p],0)
            elif p in base_absent:reason=(2,p,0)
            else:
                small=[r for r in ordinary if r<c]
                if small:reason=(4,small[0],0)
            if reason is None:reason=direct_absence(p)
            if reason is None and p not in g['valid']:
                for r in ordinary:
                    if r not in g['valid']:
                        prove_absent(r);reason=(3,r,0);break
            if reason is None:
                assert wc*beta(p)<=table[c],('live inequality failed',name,c,p)
                reason=(0,p,0);allowed.append(p);all_live.add(p)
            rows.append(reason);tag_counts[str(reason[0])]+=1
        edges.append(dict(c=c,mode='finite',tail_vertex_lower_bound=K,
                          rows=rows,allowed=allowed))
    leaf_absent=[p for p in root_candidates if p not in g['valid']]
    for p in leaf_absent:prove_absent(p)
    # Independently replay all integer witnesses.
    for v,(tag,q,s) in list(derived.items()):
        assert v not in g['known']
        if tag==1:assert 1<q<v and v%q==0
        elif tag==3:assert w.prime(q) and q not in (2,3) and (v+1)%q==0 and (q in base_absent or q in derived)
        elif tag==5:assert w.prime(q) and q not in (2,3) and (v+1)%(q*q)==0
        elif tag==6:assert w.prime(q) and q not in (2,3) and s in g['known'] and v!=s and (v+1)%q==0 and (s+1)%q==0
        elif tag==7:assert (v+1)%3**(8-g['spent3'])==0
        elif tag==8:assert q in g['no_supplier'] and (v+1)%q==0
        else:raise AssertionError(('unexpected derived tag',tag))
    for edge in edges:
        for k,(tag,q,s) in enumerate(edge['rows'],1):
            p=2*k*edge['c']-1
            if tag==0:assert p in edge['allowed']
            elif tag==1:assert 1<q<p and p%q==0
            elif tag==2:assert p in base_absent
            elif tag==3:assert w.prime(q) and q not in (2,3) and (p+1)%q==0 and (q in base_absent or q in derived)
            elif tag==4:assert w.prime(q) and q not in (2,3) and q<edge['c'] and (p+1)%q==0
            elif tag==5:assert w.prime(q) and q not in (2,3) and (p+1)%(q*q)==0
            elif tag==6:assert w.prime(q) and q not in (2,3) and s in g['known'] and p!=s and (p+1)%q==0 and (s+1)%q==0
            elif tag==7:assert p not in g['known'] and (p+1)%3**(8-g['spent3'])==0
            elif tag==8:assert q in g['no_supplier'] and (p+1)%q==0
    live_valuations=[dict(p=p,v3=w.v3(p+1),beta=str(beta(p)),
                         in_override_table=p in table)
                     for p in sorted(all_live)]
    result=dict(**row,root_candidates=root_candidates,
                base_absent=sorted(base_absent),
                derived_absences=[dict(p=p,witness=derived[p]) for p in sorted(derived)],
                leaf_absent=leaf_absent,edges=edges,
                live_valuations=live_valuations,tag_counts=tag_counts,
                standalone_integer_and_rational_replay=True)
    (DEST/(name+'.json')).write_text(json.dumps(result,indent=2)+'\n')
    summary=dict(case=name,rho=row['rho'],cap=row['decimal'],below_target=row['below_target'],
                 overrides=len(table),rows=sum(len(e['rows']) for e in edges),
                 live=len(live_valuations),derived_absences=len(derived),tag_counts=tag_counts)
    index.append(summary);print(summary,flush=True)
(DEST/'index.json').write_text(json.dumps(index,indent=2)+'\n')
