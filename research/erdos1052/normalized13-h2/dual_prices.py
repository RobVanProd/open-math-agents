"""Search prices numerically, then certify the chosen bound with Fractions.

This is mathematical feasibility data, not a Lean proof or official result.
"""
from pathlib import Path
from fractions import Fraction as F
from math import prod
import contextlib,io,json,runpy,time

folder=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
    env=runpy.run_path(str(folder/'explore.py'))
valid,parents,rows,LIMIT,tail=map(env.get,['valid','parents','rows','LIMIT','tail'])
ordered=sorted(valid,reverse=True)
alpha=lambda p:F(p+1,p)
B=lambda p:F(p+1,p-1)
pref=(1+F(1,2**17))*F(2**18,3**8*23)
lookup={p:(float(alpha(p)),float(B(p)),float(B(max(LIMIT+1,2*p-1))),valid[p].get(3,0),valid[p].get(23,0)) for p in ordered}

def numeric(s,t):
    beta={};pending={}
    sp=[s**j for j in range(9)]
    for p in ordered:
        a,b,fallback,j,l=lookup[p]
        bp=min(b,a/(sp[j]*(t if l else 1))*max(fallback,pending.get(p,0)))
        beta[p]=bp
        c=parents[p]
        if c!=1 and bp>pending.get(c,0):pending[c]=bp
    return float(pref*tail)*s**8*t*prod(max(1.,beta.get(p,float(B(p)))) for p,_,_,_,_ in rows)

started=time.monotonic()
best=min((numeric(1+i/10000,1+j/10000),i,j) for i in range(0,201,5) for j in range(0,201,5))
_,i0,j0=best
fine=min((numeric(1+i/100000,1+j/100000),i,j) for i in range(max(0,i0*10-50),i0*10+51,5) for j in range(max(0,j0*10-50),j0*10+51,5))
_,si,ti=fine
s,t=F(100000+si,100000),F(100000+ti,100000)
beta={};pending={};succ={}
for p in ordered:
    j,l=valid[p].get(3,0),valid[p].get(23,0)
    fallback=B(max(LIMIT+1,2*p-1))
    mx,nxt=pending.get(p,(F(0),None))
    if fallback>mx:mx,nxt=fallback,'tail'
    beta[p]=min(B(p),alpha(p)/(s**j*t**l)*mx)
    succ[p]=nxt
    c=parents[p]
    if c!=1 and beta[p]>pending.get(c,(F(0),None))[0]:pending[c]=(beta[p],p)
active=[];root_product=F(1)
for p,j,l,k,_ in rows:
    b=beta.get(p,B(p))
    if b<=1:continue
    root_product*=b
    chain=[];q=p
    while isinstance(q,int) and q in beta and len(chain)<15:
        chain.append({'p':q,'beta':str(beta[q]),'v3':valid[q].get(3,0),'v23':valid[q].get(23,0)})
        q=succ[q]
    active.append({'p':p,'beta':str(b),'decimal':float(b),'chain':chain,'end':q})
upper=pref*s**8*t*root_product*tail
result={'status':'exact rational feasibility only; no Lean verification','cutoff':LIMIT,'s':str(s),'t':str(t),'s_decimal':float(s),'t_decimal':float(t),'upper':str(upper),'upper_decimal':float(upper),'closes':upper<2,'margin':str(2-upper),'tail':str(tail),'root_product':str(root_product),'active_roots':active,'seconds':time.monotonic()-started,'all_beta':{str(p):str(beta[p]) for p in beta}}
(folder/'dual-results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ('all_beta','upper','margin','root_product','tail','active_roots')},indent=2))
print('Active roots:',[(x['p'],x['decimal']) for x in active])
