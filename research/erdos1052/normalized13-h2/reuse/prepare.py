"""Extract the complete prior certificate; prepare a literal-target diagnostic."""
from pathlib import Path
import hashlib
import json

base = Path(__file__).resolve().parent
source = base.parent / 'NewMergedParentProof.lean'
raw = source.read_bytes()
assert hashlib.sha256(raw).hexdigest() == 'e1fc3e332c7da6119c20ac585b25811bcf07b4a857be360d6d9c2a98fc4b9815'
old = raw.decode()
target_path = base / 'CanonicalTarget.lean'
target_bytes = target_path.read_bytes()
target_blob = hashlib.sha1(b'blob ' + str(len(target_bytes)).encode() + b'\0' + target_bytes).hexdigest()
assert target_blob == 'c097cbc40af522611a9070e7ac8e7dc70b0226f6'
target_source = target_bytes.decode()
literal_h2 = target_source[target_source.index('def H2 : Prop :='):target_source.index('theorem main :')].rstrip()
canonical_module = 'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1'
canonical_target = 'OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H2'

header = '''/-! Reuse of the merged no-11 exponent-13 chain certificate.
Credit: @RobVanProd for the insert-23 transport and exact-target wrapper.
The complete prior certificate comes from the official proof with Git blob
41406842d1ffcadd36d0fab9087e20326d22e4a4. Its original credits are preserved below.
The insert-23 interface observation was recorded by Cameron-Lyons in note 247628.
No new weighted-certificate or priority claim is made.
-/

'''

transport = '''namespace OMA.RobSaturated13Transport

open Finset

theorem insert_twenty_three {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧
      p ∉ ({3,5,7,11,13,17,19,23,103,617,398581} : Finset ℕ))
    (hE : (2^a+1)*2^18*(∏ p ∈ Q, (p+1)) =
      2^(a+1)*3^8*23*(∏ p ∈ Q,p))
    (hbud : (∑ p ∈ Q, (p+1).factorization 3) ≤ 8) :
    ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧
        p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
      (2^a+1)*2^15*(∏ p ∈ P, (p+1)) =
        2^(a+1)*3^9*(∏ p ∈ P,p) ∧
      (∑ p ∈ P, (p+1).factorization 3) ≤ 9 ∧
      (∀ p ∈ P, ¬p ∣ 11) := by
  classical
  have h23 : 23 ∉ Q := by
    intro h
    have hn := (hQ 23 h).2.2
    norm_num at hn
  let P := insert 23 Q
  have hprime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧
      p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · norm_num
    · refine ⟨(hQ p hp).1, (hQ p hp).2.1, ?_⟩
      have hn := (hQ p hp).2.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn ⊢
      tauto
  have balance : (2^a+1)*2^15*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^9*(∏ p ∈ P,p) := by
    dsimp only [P]
    rw [Finset.prod_insert h23, Finset.prod_insert h23]
    nlinarith only [hE]
  have v24 : (24 : ℕ).factorization 3 = 1 := by
    have lo := Nat.prime_three.factorization_pos_of_dvd
      (by decide : (24 : ℕ) ≠ 0) (by decide : 3 ∣ 24)
    have hi : ¬ 2 ≤ (24 : ℕ).factorization 3 := by
      intro h
      have hd := (Nat.prime_three.pow_dvd_iff_le_factorization
        (by decide : (24 : ℕ) ≠ 0)).mpr h
      norm_num at hd
    omega
  have budget : (∑ p ∈ P, (p+1).factorization 3) ≤ 9 := by
    dsimp only [P]
    rw [Finset.sum_insert h23]
    change (24 : ℕ).factorization 3 + _ ≤ 9
    rw [v24]
    omega
  refine ⟨P, hprime, balance, budget, ?_⟩
  intro p hp hd
  rcases Finset.mem_insert.mp hp with rfl | hp
  · norm_num at hd
  · have eq : p = 11 :=
      (Nat.prime_dvd_prime_iff_eq (hQ p hp).1 (by norm_num : Nat.Prime 11)).mp hd
    exact (hQ p hp).2.2 (by simp [eq])

end OMA.RobSaturated13Transport

'''

budget_start = old.index('namespace OMA.ChainBudget')
certificate_start = old.index('namespace OMA.ChainCertificate')
certificate_header = old.index('theorem eleven_dvd_of_exponent_thirteen')
body_start = old.index('  let bestLevel', certificate_header)
closing_start = old.index('  classical\n  obtain ⟨P, sub, prime, E, budget⟩ := OMA.E1052.Thirteen.saturated')
attribution = old[old.index('-- uses note'):budget_start].replace('/-!', '/-')
attribution = attribution.replace('-- uses note #223549',
    '-- The prior certificate used parent-desk note #223549.\n-- uses note #247628')
generic = old[budget_start:certificate_start]
certificate_preamble = old[certificate_start:certificate_header]
certificate_body = old[body_start:closing_start]
new_header = '''theorem saturated_without_eleven {a0 : ℕ} {P0 : Finset ℕ}
    (hprime0 : ∀ p ∈ P0, p.Prime ∧ p ≠ 2 ∧
      p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (hE0 : (2^a0+1)*2^15*(∏ p ∈ P0, (p+1)) =
      2^(a0+1)*3^9*(∏ p ∈ P0,p))
    (hbudget0 : (∑ p ∈ P0,(p+1).factorization 3) ≤ 9)
    (havoid0 : ∀ p ∈ P0, ¬p ∣ 11) : False := by
'''
new_closing = '''  classical
  exact saturated_impossible hprime0 hE0 hbudget0 (absent := 11)
    (by decide) (by decide) havoid0 (by rw [noEleven_numeric]; decide)

end OMA.ChainCertificate

'''
certificate = attribution + generic + certificate_preamble + new_header + certificate_body + new_closing
renames = {
    'OMA.ChainBudget': 'OMA.RobSaturated13Reuse.ChainBudget',
    'OMA.ChainCertificate': 'OMA.RobSaturated13Reuse.ChainCertificate',
}
for before, after in renames.items():
    certificate = certificate.replace(before, after)
wrapper = f'''theorem OMA.solution : {canonical_target} := by
  intro a Q hQ _ hE hbud _ _ _
  obtain ⟨P, hprime, balance, budget, avoid⟩ :=
    OMA.RobSaturated13Transport.insert_twenty_three hQ hE hbud
  exact OMA.RobSaturated13Reuse.ChainCertificate.saturated_without_eleven
    hprime balance budget avoid
'''
proof = 'import ' + canonical_module + '\n\n' + header + transport + certificate + wrapper
proof_path = base / 'Proof.lean'
proof_path.write_text(proof)

actual_ancestor = 'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1'
check_target = 'OMA.RobSaturated13Check.H2'
body = proof[proof.index('\n') + 1:].lstrip('\n').replace('/-!', '/-')
body = body.replace(canonical_target, check_target).replace(
    'theorem OMA.solution :', 'theorem OMA.RobSaturated13Check.checkedSolution :')
# A progress report after the short transport precedes the expensive unchanged certificate.
body = body.replace('end OMA.RobSaturated13Transport\n',
    'end OMA.RobSaturated13Transport\n\n#print axioms OMA.RobSaturated13Transport.insert_twenty_three\n', 1)
harness = (
    'import ' + actual_ancestor + '\n\n'
    '/-! Faithful independent check: actual compiled ancestor3, literal registered H2.\n'
    'Exact canonical parent import and official target guard remain separate. -/\n\n'
    'namespace OMA.RobSaturated13Check\n\n' + literal_h2 + '\n\n'
    'end OMA.RobSaturated13Check\n\n' + body +
    '\n#print axioms OMA.RobSaturated13Reuse.ChainBudget.path_bound_with_leaf_cost\n'
    '#print axioms OMA.RobSaturated13Reuse.ChainCertificate.saturated_without_eleven\n'
    '#print axioms OMA.RobSaturated13Check.checkedSolution\n'
)
harness_path = base / 'IndependentCheck.lean'
harness_path.write_text(harness)

def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()

# Confirm complete mathematical regions survived the namespace-only transformation.
unrenamed = certificate
for before, after in renames.items():
    unrenamed = unrenamed.replace(after, before)
assert generic in unrenamed
assert certificate_body in unrenamed
recovered = body.replace(check_target, canonical_target).replace(
    'theorem OMA.RobSaturated13Check.checkedSolution :', 'theorem OMA.solution :')
recovered = recovered.replace('\n#print axioms OMA.RobSaturated13Transport.insert_twenty_three\n', '')
assert recovered == proof[proof.index('\n')+1:].lstrip('\n').replace('/-!', '/-')
manifest = {
    'status': 'prepared-not-compiled',
    'prior_source': str(source), 'prior_source_sha256': hashlib.sha256(raw).hexdigest(),
    'prior_source_git_blob': '41406842d1ffcadd36d0fab9087e20326d22e4a4',
    'target_git_blob': target_blob, 'literal_H2_sha256': digest(literal_h2),
    'proof': str(proof_path), 'proof_sha256': digest(proof),
    'harness': str(harness_path), 'harness_sha256': digest(harness),
    'unchanged_regions': {
        'complete_generic_path_theorems_sha256_before_namespace_rename': digest(generic),
        'complete_local_certificate_body_sha256_before_namespace_rename': digest(certificate_body),
    },
    'transformations': [
        'Use exact canonical target import for H2 in Proof.lean',
        'Add proved insert-23 transport before prior certificate',
        'Rename two prior namespaces, preserving all references',
        'Replace outer unitary-perfect theorem header by raw saturated hypotheses',
        'Keep all prior local definitions, helper proof bodies and numeric certificate',
        'Replace final Thirteen.saturated reconstruction by applying raw hypotheses',
        'Add exact registered H2 wrapper; no extra assumptions',
        'Harness alone: actual ancestor import, literal H2 in fresh namespace, endpoint remap, axiom prints',
        'Convert secondary module docstrings to ordinary comments',
    ],
    'canonical_source_modified': False,
    'stubs_or_aliases': False,
}
(base / 'source-manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps(manifest, indent=2))
