"""Fixed rho=124/125, rounded sparse potential tables and nine-root bound."""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys
import weighted_search as w

HERE=Path(__file__).resolve().parent
RHO=Q(124,125)
DEN=10**8
ROOTS=(5,11,23,31,47,53,71,127,8191)
TAIL=Q(32768,32767)

def rounded(q): return Q((q.numerator*DEN+q.denominator-1)//q.denominator,DEN)

def make(g,cutoff):
    beta={};default={};wt={};choice={}
    for p in reversed(g['valid']):
        charge=g['charges'][p]
        wt[p]=w.alpha(p)*RHO**charge
        default[p]=(Q(2*p+2,2*p-1) if p%3==2 else w.B(p))*RHO**charge
        if p>cutoff:
            beta[p]=default[p]; choice[p]='default'; continue
        if p in g['no_supplier']:
            candidate=wt[p]
            choice[p]='no supplier'
        elif p in g['owners']:
            q=g['owners'][p]
            mx=beta[q] if g['parent'][q]==p else Q(1)
            candidate=wt[p]*mx
            choice[p]=q if g['parent'][q]==p else 'consumed elsewhere'
        else:
            mx=w.B(w.LIMIT+1); choice[p]='tail'
            for q in g['children'].get(p,[]):
                if beta[q]>mx: mx=beta[q];choice[p]=q
            candidate=rounded(wt[p]*mx)
        beta[p]=min(default[p],max(wt[p],candidate))
    needed={p for p in ROOTS if p in beta and beta[p]!=default[p]
            and (p in g['known'] or default[p]>1)}
    todo=list(needed)
    while todo:
        p=todo.pop()
        candidates=[] if p in g['no_supplier'] else \
            (([g['owners'][p]] if g['parent'][g['owners'][p]]==p else []) \
            if p in g['owners'] else g['children'].get(p,[]))
        for q in candidates:
            if wt[p]*default[q]>beta[p] and q not in needed:
                assert beta[q]!=default[q],(p,q)
                needed.add(q);todo.append(q)
    root_values=[];out=TAIL/RHO**7
    for p in ROOTS:
        if p not in g['valid']:continue
        z=beta[p]
        if p in g['known'] or z>1:
            out*=z;root_values.append((p,str(z)))
    table=[]
    for p in sorted(needed):
        t=beta[p]/wt[p]
        if p in g['owners'] or p in g['no_supplier']:
            witness_limit=0
        elif t>1:
            # Every q >= this bound has B(q) <= t.
            z=(t+1)/(t-1)
            witness_limit=(z.numerator+z.denominator-1)//z.denominator
        else:
            witness_limit=None
        table.append(dict(p=p,beta=str(beta[p]),default=str(default[p]),
                          weight=str(wt[p]),choice=choice[p],
                          tail_vertex_lower_bound=witness_limit,
                          multiplier_rows=(witness_limit//(2*p)) if witness_limit else 0))
    return dict(upper=str(out),decimal=float(out),below_target=out<w.TARGET,
                rho=str(RHO),rounding_denominator=DEN,override_cutoff=cutoff,
                root_values=root_values,root_tail=str(TAIL),table=table,
                total_multiplier_rows=sum(x['multiplier_rows'] for x in table))

if __name__=='__main__':
    output=[]
    required=[c for c in w.cases if c[0] not in
      {'donor29_missing_71','donor29_missing_283','donor29_missing_367'}]
    for name,args in required:
        g=w.build(**args)
        for cutoff in (200,500,2000,10000,w.LIMIT):
            r=make(g,cutoff)
            if r['below_target']:break
        row=dict(case=name,arguments=args,known=sorted(g['known']),spent3=g['spent3'],**r)
        output.append(row)
        print(name,r['decimal'],'PASS' if r['below_target'] else 'SURVIVES',
              'cutoff',cutoff,'table',len(r['table']),
              'witness rows',r['total_multiplier_rows'],flush=True)
    (HERE/'compact_fixed_rho.json').write_text(json.dumps(output,indent=2)+'\n')
