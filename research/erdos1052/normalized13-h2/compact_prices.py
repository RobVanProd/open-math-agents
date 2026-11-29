"""Compact exact-price bounds with generic priced B outside a small cutoff."""
from pathlib import Path
from fractions import Fraction as F
import contextlib,io,json,runpy
folder=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):env=runpy.run_path(str(folder/'explore.py'))
valid,parents,rows=map(env.get,['valid','parents','rows'])
alpha=lambda p:F(p+1,p)
B=lambda p:F(p+1,p-1)
pref=(1+F(1,2**17))*F(2**18,3**8*23)

def bound(limit,s,t):
    assert B(500)<=min(s,t)
    beta={};pending={};succ={}
    for p in sorted((p for p in valid if p<=limit),reverse=True):
        j,l=valid[p].get(3,0),valid[p].get(23,0)
        price=s**j*t**l
        fallback=B(max(limit+1,2*p-1))
        mx,nxt=pending.get(p,(F(0),None))
        if fallback>mx:mx,nxt=fallback,'tail'
        beta[p]=min(B(p)/price,alpha(p)/price*mx)
        succ[p]=nxt
        c=parents[p]
        if c!=1 and beta[p]>pending.get(c,(F(0),None))[0]:pending[c]=(beta[p],p)
    # Positive-cost roots >=500 have beta<=B(p)/min(s,t)<=1.
    # Free roots below8191 are exactly31,127 after the given exclusions.
    roots=[];product=F(1)
    for p,j,l,k,_ in rows:
        if p>=500:continue
        b=beta.get(p,B(p)/(s**j*t**l))
        if b<=1:continue
        product*=b
        chain=[];q=p
        while isinstance(q,int) and q in beta and len(chain)<20:
            chain.append(q);q=succ[q]
        roots.append({'p':p,'beta':str(b),'chain':chain,'end':q})
    tail=F(2048,2047)
    upper=pref*s**8*t*product*tail
    return {'limit':limit,'s':str(s),'t':str(t),'upper':str(upper),'decimal':float(upper),'closes':upper<2,'roots':roots,'beta':{str(p):str(v) for p,v in beta.items()}}

results=[]
for s,t in [(F(20083,20000),F(4023,4000)),(F(201,200),F(201,200)),(F(501,499),F(201,200))]:
    for limit in [1000,2000,5000,10000,20000,50000,200000]:
        results.append(bound(limit,s,t))
(folder/'compact-results.json').write_text(json.dumps(results,indent=2)+'\n')
for r in results:print(r['s'],r['t'],'limit',r['limit'],'upper',r['decimal'],'closes',r['closes'])
first=next(r for r in results if r['closes'])
print('First close roots:',json.dumps(first['roots'],indent=2))
