"""Generate concrete Lean potential/edge proofs from audited rational data.
The generated source imports only E11Common. No target or sibling proof is used.
"""
from pathlib import Path
from fractions import Fraction as Q
import json
import sys

HERE=Path(__file__).resolve().parent
DATA=HERE.parent/'numeric/certificates'

def qlean(x):
    z=Q(x)
    return f'({z.numerator} / {z.denominator} : ℚ)'

def ns(xs):return '['+', '.join(map(str,xs))+']'
def v3(n):
    e=0
    while n%3==0:e+=1;n//=3
    return e,n

def triple(t):return '('+', '.join(map(str,t))+')'

def generate(d):
    name=d['case']; rho=Q(d['rho'])
    core=d['known']; no_supplier=d['arguments'].get('no_supplier',[])
    table={x['p']:Q(x['beta']) for x in d['table']}
    absent=d['leaf_absent']
    nodes=sorted(set(table)|{x['p'] for x in d['live_valuations']}|set(d['root_candidates'])|
                 {e['owner'] for e in d['edges'] if e['mode']=='spent_owner'})
    def bval(n):
        if n in absent:return Q(1)
        if n in table:return table[n]
        e,_=v3(n+1)
        return (Q(2*n+2,2*n-1) if n%3==2 else Q(n+1,n-1))*rho**e
    def wval(n):
        e,_=v3(n+1)
        return Q(n+1,n)*rho**e
    out=['import E11Common','',
         '/-! Concrete sparse potential certificate for '+name+'.',
         'Numerical path design: Dolcruz; weighted framework: DPS0340.',
         'This generated file proves every valuation, table entry, and transfer inequality. -/',
         '',f'namespace E11Forest.Case_{name}','','open Finset','',
         f'def seedForbid : List ℕ := {ns(d["base_absent"])}',
         f'def core : List ℕ := {ns(core)}',
         f'def noSupplier : List ℕ := {ns(no_supplier)}',
         f'def spent : ℕ := {d["spent3"]}',
         f'def tokens : ℕ := {7-d["spent3"]}',
         'def dag : List (ℕ × (ℕ × ℕ × ℕ)) := ['+
           ', '.join('('+str(x['p'])+', '+triple(x['witness'])+')' for x in d['derived_absences'])+']',
         'def forbid : List ℕ := absenceDAGForbid seedForbid dag','',
         'theorem extend_context {R : Finset ℕ}',
         '    (ctx : CaseContext R seedForbid core noSupplier tokens) :',
         '    CaseContext R forbid core noSupplier tokens := by',
         '  exact absence_dag_sound (dag := dag) ctx (by decide)','',
         f'def rho : ℚ := {qlean(rho)}',
         'theorem rho_pos : 0 < rho := by norm_num [rho]',
         'theorem rho_le_one : rho ≤ 1 := by norm_num [rho]','',
         'def beta (p : ℕ) : ℚ :=']
    for p in absent:out.append(f'  if p = {p} then 1 else')
    for p,b in table.items():out.append(f'  if p = {p} then {qlean(b)} else')
    out += ['  default_potential rho p','']
    for n in nodes:
        e,u=v3(n+1)
        out += [f'theorem hv_{n} : ({n} + 1).factorization 3 = {e} := by',
                f'  exact v3_eq_of_mul (u := {u}) (by norm_num) (by norm_num)','',
                f'theorem bv_{n} : beta {n} = {qlean(bval(n))} := by']
        if n in table or n in absent:
            out += ['  norm_num [beta]','']
        else:
            out += [f'  change default_potential rho {n} = {qlean(bval(n))}',
                    '  unfold default_potential rho',f'  rw [hv_{n}]','  norm_num','']
        if n in table:
            out += [f'theorem wv_{n} : weighted_factor rho {n} = {qlean(wval(n))} := by',
                    '  unfold weighted_factor rho',f'  rw [hv_{n}]','  norm_num','']
    out += ['theorem bounds {R : Finset ℕ}',
            '    (ctx : CaseContext R forbid core noSupplier tokens) :',
            '    ∀ p ∈ R, weighted_factor rho p ≤ beta p ∧',
            '      beta p ≤ default_potential rho p := by',
            '  intro p hp']
    for p in absent:
        out += [f'  by_cases h_{p} : p = {p}', '  · subst p',
                f'    exact False.elim (ctx.absent {p} hp (by decide))']
    for p in table:
        out += [f'  by_cases h_{p} : p = {p}','  · subst p',
                f'    rw [wv_{p}, bv_{p}]','    unfold default_potential rho',
                f'    rw [hv_{p}]','    norm_num']
    neg=', '.join(f'if_neg h_{p}' for p in absent+list(table))
    out += ['  have hdefault : beta p = default_potential rho p := by',
            f'    simp only [beta, {neg}]',
            '  rw [hdefault]',
            '  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le, le_rfl⟩','']
    for edge in d['edges']:
        if edge['mode']!='finite':continue
        c=edge['c']
        out += [f'def edge_{c} : List (ℕ × ℕ × ℕ) := [']
        rows=edge['rows']
        for i in range(0,len(rows),8):
            s=', '.join(triple(t) for t in rows[i:i+8])
            if i+8<len(rows):s+=','
            out.append('  '+s)
        out += [']','', 'set_option maxRecDepth 4096 in',
                f'theorem edge_{c}_length : edge_{c}.length = {len(rows)} := by rfl','',
                'set_option maxRecDepth 4096 in',f'theorem edge_{c}_checked :',
                f'    allEdgeWitnesses {c} {ns(edge["allowed"])} forbid core noSupplier tokens edge_{c} = true := by']
        out += [f'  apply allEdgeWitnesses_of_linear {c} {ns(edge["allowed"])} forbid core noSupplier tokens edge_{c}',
                '  decide','']
    out += ['theorem step {R : Finset ℕ}',
            '    (ctx : CaseContext R forbid core noSupplier tokens) :',
            '    ∀ p ∈ R, ∀ c ∈ R, c ∣ p + 1 →',
            '      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → c ≤ q) →',
            '      weighted_factor rho c * beta p ≤ beta c := by',
            '  intro p hp c hc hdiv hleast']
    for c in absent:
        out += [f'  by_cases h_{c} : c = {c}','  · subst c',
                f'    exact False.elim (ctx.absent {c} hc (by decide))']
    for edge in d['edges']:
        c=edge['c'];mode=edge['mode']
        out += [f'  by_cases h_{c} : c = {c}','  · subst c']
        if mode=='no_supplier':
            out += [f'    exact False.elim (ctx.noSupplied p hp {c} (by decide) hdiv)']
        elif mode=='spent_owner':
            s=edge['owner'];par=edge['selected_predecessor']
            out += [f'    by_cases howner : p = {s}','    · subst p']
            if par==c:
                out += [f'      rw [wv_{c}, bv_{s}, bv_{c}]','      norm_num']
            else:
                out += [f'      have hbad := hleast {par} (by norm_num) (by decide) (by decide) (by decide)',
                        '      omega']
            out += [f'    · exact False.elim (ctx.noUsed p hp {s} (by decide) {c}',
                    '        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)']
        else:
            allowed=edge['allowed'];K=edge['tail_vertex_lower_bound']
            out += [f'    obtain ha | ht := child_cases_of_witnesses ctx edge_{c}_checked hp hdiv',
                    '      (by norm_num) (by decide) hleast']
            if not allowed:
                out += ['    · exact False.elim (List.not_mem_nil ha)']
            else:
                out += ['    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha']
                if len(allowed)==1:
                    out += ['      subst p',f'      rw [wv_{c}, bv_{allowed[0]}, bv_{c}]','      norm_num']
                else:
                    out += ['      rcases ha with '+' | '.join('rfl' for _ in allowed)]
                    for p in allowed:
                        out += [f'      · rw [wv_{c}, bv_{p}, bv_{c}]','        norm_num']
            out += [f'    · have hcut : {K} ≤ p := by',
                    f'        rw [edge_{c}_length] at ht','        omega',
                    f'      apply potential_step_from_cut (cut := {K}) rho_pos rho_le_one',
                    '        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2',
                    f'      rw [wv_{c}, bv_{c}]','      norm_num']
    neg=', '.join(f'if_neg h_{p}' for p in absent+list(table))
    out += ['  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1',
            '    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2',
            '    hdiv (bounds ctx p hp).2',
            f'  simp only [beta, {neg}]','',f'end E11Forest.Case_{name}','']
    return '\n'.join(out)

if __name__=='__main__':
    names=[x['case'] for x in json.loads((DATA/'index.json').read_text())]
    if len(sys.argv)>1 and sys.argv[1]!='all':names=[sys.argv[1]]
    for name in names:
        d=json.loads((DATA/(name+'.json')).read_text())
        path=HERE/('Case_'+name+'.lean')
        path.write_text(generate(d))
        print(path.name,path.stat().st_size,flush=True)
