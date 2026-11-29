"""Exact-rational feasibility analysis only; no Lean proof is claimed."""
from fractions import Fraction as F
from functools import reduce
import json
from pathlib import Path
import sympy as s
import time

EX={2,3,5,7,11,13,17,19,23,103,617,398581}
LIMIT=200000
K=25
alpha=lambda p:F(p+1,p)
B=lambda p:F(p+1,p-1)
started=time.monotonic()
valid={}
parents={}
for p in s.primerange(29,LIMIT+1):
    if p in EX:continue
    fs=s.factorint(p+1)
    if fs.get(3,0)>8 or fs.get(23,0)>1:continue
    odd={q:e for q,e in fs.items() if q not in (2,3,23)}
    if any(e>1 or q not in valid for q,e in odd.items()):continue
    valid[p]=fs
    parents[p]=min(odd,default=1)
beta={};succ={};pending={}
for p in sorted(valid,reverse=True):
    mx,nxt=pending.get(p,(F(1),None))
    fallback=B(max(LIMIT+1,2*p-1))
    if fallback>mx:mx,nxt=fallback,'tail'
    beta[p]=min(B(p),alpha(p)*mx)
    succ[p]=nxt
    c=parents[p]
    if c!=1 and beta[p]>pending.get(c,(F(1),None))[0]:pending[c]=(beta[p],p)

rows=[]
for l in range(2):
    for j in range(9):
        for k in range(1,K):
            p=2**k*3**j*23**l-1
            if p not in EX and s.isprime(p):
                assert p>LIMIT or p in valid
                rows.append((p,j,l,k,beta.get(p,B(p))))
rows.sort()
free=reduce(lambda x,r:x*r[4],(r for r in rows if r[1]==r[2]==0),F(1))
dp={(0,0):(F(1),[])}
for p,j,l,k,b in rows:
    if j==l==0:continue
    nxt=dict(dp)
    for (a,c),(v,sel) in dp.items():
        if a+j<=8 and c+l<=1 and v*b>nxt.get((a+j,c+l),(F(0),[]))[0]:
            nxt[a+j,c+l]=(v*b,sel+[p])
    dp=nxt
best=max(dp.items(),key=lambda x:x[1][0])
tail=F(1)
for l in range(2):
    for j in range(9):
        t=2**(K-1)*3**j*23**l
        tail*=F(t,t-2)
upper=(1+F(1,2**17))*F(2**18,3**8*23)*free*best[1][0]*tail
chains=[]
for p,j,l,k,b in rows:
    if p>10000:continue
    chain=[];q=p
    while isinstance(q,int) and q in beta and len(chain)<12:
        chain.append({'p':q,'beta':str(beta[q]),'decimal':float(beta[q]),'cost3':valid[q].get(3,0),'cost23':valid[q].get(23,0)})
        q=succ[q]
    chains.append({'root':p,'chain':chain,'end':q})
result={
 'status':'exact rational exploration; no Lean proof',
 'successor_cutoff':LIMIT,'tail_k_start':K,'valid_primes':len(valid),
 'generic_root_count':len(rows),'best_leaf_budget':best[0],'best_leaves':best[1][1],
 'free_leaf_product':str(free),'budgeted_leaf_product':str(best[1][0]),
 'tail':str(tail),'tail_decimal':float(tail),'upper':str(upper),
 'upper_decimal':float(upper),'closes':upper<2,'chains':chains,
 'seconds':time.monotonic()-started,
}
# Stronger diagnostic: account for the 3/23 costs along each entire path,
# then allocate the common budget across roots. Unknown continuations above
# LIMIT keep their full B bound and charge no cost, which is conservative.
path_states={};incoming={}
for p in sorted(valid,reverse=True):
    jp,lp=valid[p].get(3,0),valid[p].get(23,0)
    states={(jp,lp):(min(B(p),alpha(p)*B(max(LIMIT+1,2*p-1))),[p,'tail'])}
    for (j,l),(v,chain) in incoming.get(p,{}).items():
        key=(jp+j,lp+l)
        if key[0]>8 or key[1]>1:continue
        value=min(B(p),alpha(p)*v)
        if value>states.get(key,(F(0),[]))[0]:states[key]=(value,[p]+chain)
    path_states[p]=states
    c=parents[p]
    if c!=1:
        dest=incoming.setdefault(c,{})
        for key,item in states.items():
            if item[0]>dest.get(key,(F(0),[]))[0]:dest[key]=item

global_states={(0,0):(F(1),[])}
for p,j,l,k,_ in rows:
    options=path_states.get(p,{(j,l):(B(p),[p,'unscanned'])})
    nxt=dict(global_states)
    for (a,c),(v,chosen) in global_states.items():
        for (u,w),(value,chain) in options.items():
            key=(a+u,c+w)
            if key[0]>8 or key[1]>1:continue
            candidate=v*value
            if candidate>nxt.get(key,(F(0),[]))[0]:nxt[key]=(candidate,chosen+[{'root':p,'cost':[u,w],'chain':chain,'value':str(value)}])
    global_states=nxt
best_path=max(global_states.items(),key=lambda item:item[1][0])
path_upper=(1+F(1,2**17))*F(2**18,3**8*23)*best_path[1][0]*tail
result['path_budget']={'budget':best_path[0],'upper':str(path_upper),'decimal':float(path_upper),'closes':path_upper<2,'chosen':best_path[1][1]}
out=Path(__file__).resolve().parent/'results.json'
out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ('chains','upper','free_leaf_product','budgeted_leaf_product','tail')},indent=2))
print('Path-budget bound:',float(path_upper),'closes:',path_upper<2)
print('Path choices:',json.dumps(best_path[1][1],indent=2))
