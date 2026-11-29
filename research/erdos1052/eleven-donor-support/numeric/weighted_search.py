"""Search finite rational potential tables for the exact seven-budget forest.

Every finite edge uses the least odd prime divisor other than 3. Primes in a
prescribed closed core consume their ordinary factors once. Outside the finite
table, use the proved beta0 potential (or its larger B upper bound for tails).
This is numerical certificate design, not a Lean proof or acceptance claim.
"""
from fractions import Fraction as Q
from pathlib import Path
from functools import cache
from math import prod
from collections import Counter
import json
import sys
import time
from sympy import isprime

HERE=Path(__file__).resolve().parent
LIMIT=int(sys.argv[1]) if len(sys.argv)>1 else 20000
BASE_FORBIDDEN={2,3,7,17,67,83,331,661}
TARGET=Q(1601,1000)

spf=list(range(LIMIT+2))
for p in range(2,int((LIMIT+1)**0.5)+1):
    if spf[p]==p:
        for n in range(p*p,LIMIT+2,p):
            if spf[n]==n: spf[n]=p
primes=[p for p in range(3,LIMIT+1) if spf[p]==p]

@cache
def factors(n):
    out={}
    while n>1:
        p=spf[n]
        out[p]=out.get(p,0)+1
        n//=p
    return out

@cache
def prime(p): return bool(isprime(p))

def alpha(p,Q=Q): return Q(p+1)/Q(p)
def B(p,Q=Q): return Q(p+1)/Q(p-1)
def v3(n):
    j=0
    while n%3==0: j+=1; n//=3
    return j

def build(core=(), absent=(), no_supplier=(), min_five_donor=0):
    known=set(core)
    while True:
        old=known.copy()
        for p in old: known.update(r for r in factors(p+1) if r not in (2,3))
        if known==old: break
    owners={}
    spent3=0
    for p in known:
        spent3+=factors(p+1).get(3,0)
        for r,e in factors(p+1).items():
            if r in (2,3): continue
            assert e==1 and r not in owners
            owners[r]=p
    forbidden=BASE_FORBIDDEN|set(absent)
    assert not known & forbidden
    valid=[]; validset=set(); parent={}; charges={}; children={}
    for p in primes:
        if p in forbidden: continue
        fs=factors(p+1)
        rs={r for r in fs if r not in (2,3)}
        if any(fs[r]!=1 or r not in validset for r in rs): continue
        if any(r in no_supplier for r in rs): continue
        if p<min_five_donor and 5 in rs: continue
        if any(r in owners and owners[r]!=p for r in rs): continue
        if p not in known and fs.get(3,0)>7-spent3: continue
        valid.append(p); validset.add(p)
        parent[p]=min(rs,default=1)
        charges[p]=fs.get(3,0)
        if parent[p]!=1: children.setdefault(parent[p],[]).append(p)
    assert known<=validset, (known-validset)
    roots=[]
    for j in range(8):
        for i in range(1,32):
            p=2**i*3**j-1
            if p in forbidden or p<3 or not prime(p): continue
            if p not in known and j>7-spent3: continue
            if p<=LIMIT and p not in validset: continue
            roots.append((p,j))
    return dict(known=known,owners=owners,spent3=spent3,valid=valid,
                parent=parent,charges=charges,children=children,roots=roots,
                forbidden=forbidden,no_supplier=set(no_supplier),
                min_five_donor=min_five_donor)

def evaluate(g,rho,exact=False,details=False):
    Qn=Q if exact else float
    rho=Qn(rho)
    beta={}; beta0={}; succ={}
    fallback=B(LIMIT+1,Qn)
    for p in reversed(g['valid']):
        charge=g['charges'][p]
        w=alpha(p,Qn)*rho**charge
        default=(Qn(2*p+2)/Qn(2*p-1) if p%3==2 else B(p,Qn))*rho**charge
        beta0[p]=default
        if p in g['owners']:
            owner=g['owners'][p]
            if g['parent'][owner]==p:
                candidate=w*beta[owner]; nxt=owner
            else:
                candidate=w; nxt=None
        else:
            mx=fallback; nxt='tail'
            for q in g['children'].get(p,[]):
                if beta[q]>mx: mx=beta[q]; nxt=q
            candidate=w*mx
        beta[p]=min(default,max(w,candidate))
        succ[p]=nxt if candidate<default else 'default'
    root_values=[]
    out=Qn(1)
    for p,j in g['roots']:
        z=beta.get(p,(Qn(2*p+2)/Qn(2*p-1) if p%3==2 else B(p,Qn))*rho**j)
        if p in g['known'] or z>1:
            out*=z; root_values.append((p,z))
    far=Qn(2**32)/Qn(2**32-6)
    out*=far/rho**7
    if not details:return out
    needed={p for p,j in g['roots'] if p in beta and beta[p]!=beta0[p]
            and (p in g['known'] or beta0[p]>1)}
    todo=list(needed)
    while todo:
        p=todo.pop()
        if p in g['owners']:
            q=g['owners'][p]
            candidates=[q] if g['parent'][q]==p else []
        else: candidates=g['children'].get(p,[])
        w=alpha(p)*rho**g['charges'][p]
        for q in candidates:
            if w*beta0[q]>beta[p] and q not in needed:
                needed.add(q);todo.append(q)
    return dict(upper=out,root_values=root_values,beta=beta,beta0=beta0,
                needed=sorted(needed),successors=succ)

cases=[('no5',dict(absent=(5,))),
       ('no_donor',dict(core=(5,),no_supplier=(5,))),
       ('donor_ge127',dict(core=(5,),min_five_donor=127))]
cases += [('donor_'+str(q),dict(core=(5,q))) for q in (59,79,89,109)]
cases += [('donor29_missing_'+str(p),dict(core=(5,29),absent=(p,)))
          for p in (11,23,31,43,47,61,71,127,283,367)]
known=[5,11,23,29,31,43,47,61]
for p in (71,127,283,367):
    cases.append(('seeded_missing_'+str(p),dict(core=tuple(known),absent=(p,))))
    known.append(p)

if __name__=='__main__':
    output=[]
    start=time.monotonic()
    for name,args in cases:
        g=build(**args)
        grid=[Q(k,1000) for k in range(900,1000)]+[Q(1)]
        best=min(grid,key=lambda rho:evaluate(g,float(rho)))
        best=min([Q(best.numerator*1000+k,best.denominator*1000)
                  for k in range(-500,501,20)
                  if 0<Q(best.numerator*1000+k,best.denominator*1000)<=1],
                 key=lambda rho:evaluate(g,float(rho)))
        r=evaluate(g,best,True,True)
        row=dict(case=name,arguments=args,limit=LIMIT,rho=str(best),
                 upper=str(r['upper']),decimal=float(r['upper']),
                 below_target=r['upper']<TARGET,
                 known=sorted(g['known']),spent3=g['spent3'],valid_count=len(g['valid']),
                 root_values=[(p,str(z)) for p,z in r['root_values']],
                 needed_overrides=[dict(p=p,beta=str(r['beta'][p]),
                                      beta0=str(r['beta0'][p]),
                                      successor=r['successors'][p]) for p in r['needed']])
        output.append(row)
        (HERE/('weighted_'+str(LIMIT)+'.json')).write_text(json.dumps(output,indent=2)+'\n')
        print(name,'rho',best,'cap',float(r['upper']),
              'PASS' if row['below_target'] else 'SURVIVES',
              'overrides',len(r['needed']),'valid',len(g['valid']),flush=True)
    print('elapsed',time.monotonic()-start,flush=True)
