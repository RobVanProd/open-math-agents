"""Audit final data without importing the search/admissibility graph.

Checks witness semantics, core valuation budgets, all sparse potential bounds,
owner transfers, root masking, and the exact root-product cap independently.
"""
from pathlib import Path
from fractions import Fraction as Q
from functools import cache
from math import prod
import json,hashlib
from sympy import factorint,isprime

HERE=Path(__file__).resolve().parent
DATA=HERE/'certificates'
TARGET=Q(1601,1000)

@cache
def prime(p):return bool(isprime(p))

def v3(n):
    e=0
    while n%3==0:e+=1;n//=3
    return e

def witness(c,p,t,allowed,forbid,core,noSup,tokens):
    tag,q,s=t
    if tag==0:return p in allowed
    if tag==1:return 1<q<p and p%q==0
    if tag==2:return p in forbid
    if tag==3:return q in forbid and prime(q) and q not in (2,3) and (p+1)%q==0
    if tag==4:return prime(q) and q not in (2,3) and q<c and (p+1)%q==0
    if tag==5:return prime(q) and q not in (2,3) and (p+1)%(q*q)==0
    if tag==6:return s in core and prime(q) and q not in (2,3) and (s+1)%q==0 and p!=s and (p+1)%q==0
    if tag==7:return p not in core and (p+1)%3**(tokens+1)==0
    if tag==8:return q in noSup and (p+1)%q==0
    return False

rows=[]
for summary in json.loads((DATA/'index.json').read_text()):
    path=DATA/(summary['case']+'.json')
    d=json.loads(path.read_text())
    rho=Q(d['rho']);assert 0<rho<=1
    core=set(d['known']);assert len(core)==len(d['known'])
    absent=set(d['base_absent']);noSup=set(d['arguments'].get('no_supplier',[]))
    assert not core&absent and all(prime(p) and p not in (2,3) for p in core)
    for p in core:
        assert set(map(int,factorint(p+1)))-{2,3}<=core
    spent=sum(v3(p+1) for p in core);tokens=7-spent
    assert spent==d['spent3'] and tokens>=0
    original=set(absent)
    for e in d['derived_absences']:
        p=e['p'];assert p not in core
        assert witness(0,p,e['witness'],[],absent,core,noSup,tokens)
        if e['witness'][0]==3:assert e['witness'][1]<p
        absent.add(p)
    masked=set(d['leaf_absent']);assert masked<=absent
    override={x['p']:Q(x['beta']) for x in d['table']}
    assert not set(override)&masked
    def weight(p):return Q(p+1,p)*rho**v3(p+1)
    def default(p):return (Q(2*p+2,2*p-1) if p%3==2 else Q(p+1,p-1))*rho**v3(p+1)
    def beta(p):return Q(1) if p in masked else override.get(p,default(p))
    for p,value in override.items():
        assert weight(p)<=value<=default(p)
    total_rows=0;owner_count=0
    for e in d['edges']:
        c=e['c'];assert prime(c) and c not in (2,3)
        if e['mode']=='no_supplier':
            assert c in noSup and beta(c)==weight(c)
            continue
        if e['mode']=='spent_owner':
            s=e['owner'];pred=e['selected_predecessor'];owner_count+=1
            assert s in core and (s+1)%c==0
            if pred==c:assert weight(c)*beta(s)<=beta(c)
            else:assert prime(pred) and pred not in (2,3) and pred<c and (s+1)%pred==0
            continue
        K=e['tail_vertex_lower_bound']
        assert K>=2 and len(e['rows'])==K//(2*c)
        assert 2*(len(e['rows'])+1)*c-1>=K
        assert weight(c)*Q(K+1,K-1)<=beta(c)
        for k,t in enumerate(e['rows'],1):
            p=2*k*c-1
            assert p<K
            assert witness(c,p,t,e['allowed'],absent,core,noSup,tokens)
            if t[0]==0:assert weight(c)*beta(p)<=beta(c)
        total_rows+=len(e['rows'])
    roots=set(d['root_candidates'])
    G={p for p in core if (p+1)%3==0 and set(map(int,factorint(p+1)))<={2,3}}
    F={p for p in roots-{31,127,8191} if p not in masked and beta(p)>1}
    assert G<=roots and not G&masked
    cap=prod((beta(p) for p in G),start=Q(1))*prod((beta(p) for p in F-G),start=Q(1))
    cap*=beta(31)*beta(127)*beta(8191)*Q(32768,32767)/rho**7
    assert cap==Q(d['upper']) and cap<TARGET
    for p,b in d['root_values']:assert beta(p)==Q(b)
    L=187 if rho==Q(124,125) else 299
    assert rho in (Q(124,125),Q(199,200))
    assert (2*L+2)*rho<=2*L-1
    exceptional=[]
    for i in range(1,16):
        for j in range(1,9):
            p=2**i*3**j-1
            if p<L and prime(p) and p not in original and default(p)>1:
                exceptional.append(p)
    assert set(exceptional)<=roots
    rows.append(dict(case=d['case'],status='all_exact_checks_passed',
                     core=d['known'],spent3=spent,tokens=tokens,mandatory_roots=sorted(G),
                     optional_roots=sorted(F-G),root_cutoff=L,owned_overrides=owner_count,
                     witness_rows=total_rows,exact_upper=str(cap),
                     data_sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
result=dict(cases=len(rows),all_passed=True,checks_use_search_graph=False,records=rows)
(HERE/'independent-audit.json').write_text(json.dumps(result,indent=2)+'\n')
print('Independent exact audit passed for',len(rows),'cases.')
for r in rows:print(r['case'],'spent',r['spent3'],'owners',r['owned_overrides'],'rows',r['witness_rows'])
