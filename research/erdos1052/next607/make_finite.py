from pathlib import Path
import sympy as sp

# Arithmetic generator only. No Lean invocation or remote action.
head = """import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
Finite successor certificates for the next 3967-only 607 support refinement.
The block method reuses our checked first support proof; all new finite
propositions retain full kernel-checkable proof bodies.
-/
namespace OMA.Rob257Next607

def core : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967}

"""
cases = [
    ('223', 223, 897, [p for p in sp.primerange(3,449) if p not in (223,257)], '{1783}', True),
    ('3967', 3967, 32, [3,5,7,11,13], '{7933}', False),
    ('607', 607, 64, list(sp.primerange(3,32)), '{1213, 19423}', False),
    ('19423', 19423, 8, [3], '∅', False),
]
s=head
progress=[]
for label,c,K,S,U,support in cases:
 nums=', '.join(map(str,S))
 s+=f'def avoid{label} : Finset ℕ := {{{nums}}}\n\n'
 typ=f'r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r ≤ 5056 ∧ (r < {c} ∨ r ∉ core ∨ r ∈ (∅ : Finset ℕ))' if support else f'r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < {c}'
 s+=f'''set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid{label}_spec : ∀ r ∈ avoid{label}, {typ} := by
  simp only [avoid{label}, {"Finset.forall_mem_insert, " if len(S) > 1 else ""}Finset.mem_singleton, forall_eq]
  norm_num [core]

'''
 progress.append(f'avoid{label}_spec')
 good=[t for t in range(K) if t%2==0 and all(c*t%r for r in S) and c*t%(c*c)]
 goodlit='{'+', '.join(map(str,good))+'}'
 blocks=[]
 for j,off in enumerate(range(0,K,64)):
  width=min(64,K-off)
  # A finite certificate needs only one forbidden divisor for each rejected
  # even quotient, keeping reflection small without changing assumptions.
  needed=set()
  for t in range(off,off+width):
   if t%2 or t in good or c*t%(c*c)==0: continue
   needed.add(next(r for r in S if c*t%r==0))
  sb=sorted(needed)
  sblit='{'+', '.join(map(str,sb))+'}' if sb else '∅'
  assert all(t%2 or any(c*t%r==0 for r in sb) or c*t%(c*c)==0 or t in good for t in range(off,off+width))
  name=f'classify{label}_block{j}'
  sub=f'guard{label}_block{j}'
  s+=f'''private lemma {sub} : ({sblit} : Finset ℕ) ⊆ avoid{label} := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma {name} : ∀ u : Fin {width},
    ({off} + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({sblit} : Finset ℕ), ¬ r ∣ {c} * ({off} + (u : ℕ))) →
    ¬ {c} * {c} ∣ {c} * ({off} + (u : ℕ)) →
    {off} + (u : ℕ) ∈ ({goodlit} : Finset ℕ) := by
  decide +kernel

'''
  progress.append(name)
  blocks.append((off,width,name,sub))
 s+=f'''set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify{label} : ∀ t : Fin {K}, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid{label}, ¬ r ∣ {c} * (t : ℕ)) →
    ¬ {c} * {c} ∣ {c} * (t : ℕ) →
    (t : ℕ) ∈ ({goodlit} : Finset ℕ) := by
  intro t heven ha hs
'''
 for j,(off,width,name,sub) in enumerate(blocks):
  last=j==len(blocks)-1
  indent='  ' if last else '    '
  if not last:s+=f'  by_cases h{j} : (t : ℕ) < {off+width}\n  · '
  else:s+='  '
  s+=f'''have hu : (t : ℕ) - {off} < {width} := by omega
{indent}have heq : {off} + ((t : ℕ) - {off}) = (t : ℕ) := by omega
{indent}have h := {name} ⟨(t : ℕ) - {off}, hu⟩
{indent}rw [heq] at h
{indent}exact h heven (fun r hr => ha r ({sub} hr)) hs
'''
 s+='\n'
 progress.append(f'classify{label}')
 s+=f'''set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table{label} : ∀ t : Fin {K},
    (∀ r ∈ avoid{label}, ¬ r ∣ {c} * (t : ℕ)) →
    ¬ {c} * {c} ∣ {c} * (t : ℕ) →
    ({c} * (t : ℕ) - 1).Prime →
    {c} * (t : ℕ) - 1 ∈ ({U} : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify{label} t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with {' | '.join(['ht']*len(good))}
  all_goals norm_num [ht] at hp
'''
 if U!='∅':s+='  all_goals norm_num [ht]\n'
 s+='\n'
 progress.append(f'table{label}')
# Diagnostics follow the declaration just checked, inside the namespace.
probe='import Mathlib.Data.Finset.Insert\nimport Mathlib.Tactic.NormNum\nimport Mathlib.Tactic.NormNum.Prime\n\nnamespace OMA.Rob257Next607\n\ndef core'+s.split('def core',1)[1]
import re
for name in reversed(progress):
 pat=r'((?:private )?lemma '+re.escape(name)+r'\b[\s\S]*?)(?=\n(?:set_option|private lemma|lemma|def)|\Z)'
 m=re.search(pat,probe)
 assert m, name
 probe=probe[:m.end()]+f'\n#print axioms {name}\n'+probe[m.end():]
probe+='end OMA.Rob257Next607\n'
Path('round9/next607/FiniteNext607Probe.lean').write_text(probe)

s += 'end OMA.Rob257Next607\n'
Path('round9/next607/FiniteNext607.lean').write_text(s)
print({'source_lines':len(s.splitlines()),'probe_lines':len(probe.splitlines())})
