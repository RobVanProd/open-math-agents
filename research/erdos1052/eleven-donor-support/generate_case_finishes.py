"""Generate kernel-checkable completion wrappers for the 17 finite cases.

The JSON proposes finite sets and numerical values. Lean proves all membership,
valuation-budget, root-smoothness, and rational comparison claims in the output.
The companion case generator supplies the independently checked beta/bounds/step
definitions; no Python computation is an assumption of a Lean theorem.
"""
from fractions import Fraction
import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
INPUT = HERE / 'numeric' / 'certificates'
OUTPUT = HERE / 'finishes'
MERSENNE = {31, 127, 8191}
EXCEPTIONS_124 = [5, 11, 23, 47, 53, 71]
EXCEPTIONS_199 = EXCEPTIONS_124 + [191]


def finset(values):
    return '∅' if not values else '{' + ', '.join(map(str, values)) + '}'


def two_three(p):
    value, a, b = p + 1, 0, 0
    while value % 2 == 0:
        a += 1
        value //= 2
    while value % 3 == 0:
        b += 1
        value //= 3
    return (a, b) if value == 1 else None


def beta_value(data, p):
    if p in data['leaf_absent']:
        return Fraction(1)
    overrides = {row['p']: Fraction(row['beta']) for row in data['table']}
    if p in overrides:
        return overrides[p]
    value, exponent = p + 1, 0
    while value % 3 == 0:
        exponent += 1
        value //= 3
    base = Fraction(2 * p + 2, 2 * p - 1) if p % 3 == 2 else Fraction(p + 1, p - 1)
    return base * Fraction(data['rho']) ** exponent


def membership_cases(set_name, values, hypothesis):
    if not values:
        return [f'  simp [{set_name}] at {hypothesis}']
    membership_lemmas = 'mem_singleton' if len(values) == 1 else 'mem_insert, mem_singleton'
    return [
        f'  simp only [{set_name}, {membership_lemmas}] at {hypothesis}',
        f'  rcases {hypothesis} with ' + ' | '.join('rfl' for _ in values),
    ]


def generate(data):
    name = data['case']
    namespace = 'E11Forest.Case_' + name
    rho = Fraction(data['rho'])
    assert rho in (Fraction(124, 125), Fraction(199, 200))
    exceptions = EXCEPTIONS_199 if rho == Fraction(199, 200) else EXCEPTIONS_124
    default_theorem = 'three_root_default_199_le_one' if rho == Fraction(199, 200) else 'three_root_default_124_le_one'
    mandatory = sorted(p for p in data['known'] if two_three(p) and two_three(p)[1] > 0)
    roots = {p: Fraction(value) for p, value in data['root_values']}
    optional = sorted(p for p, value in roots.items()
                      if value > 1 and p not in mandatory and p not in MERSENNE)
    assert set(mandatory) <= set(data['known'])
    assert set(mandatory) <= set(roots)
    assert set(optional) <= set(exceptions)
    for p, value in roots.items():
        assert value == beta_value(data, p), (name, p, value, beta_value(data, p))
    for p in exceptions:
        if p not in mandatory and p not in optional:
            assert beta_value(data, p) <= 1, (name, 'omitted exceptional root', p)
    for p in MERSENNE:
        assert beta_value(data, p) >= 1, (name, 'Mersenne lower bound', p)
    cap = Fraction(32768, 32767)
    for p in mandatory + optional + sorted(MERSENNE):
        cap *= beta_value(data, p)
    assert cap / rho ** 7 == Fraction(data['upper']), (name, 'root cap differs')
    assert cap < Fraction(1601, 1000) * rho ** 7, (name, 'cap does not close')

    lines = [
        'import E11Common', '',
        '/- Completion of the finite potential certificate for ' + name + '.',
        'The complete companion Case_' + name + ' source precedes this component',
        'in the local check and in the final one-file proof. -/', '',
        'namespace ' + namespace, '', 'open Finset', '',
        'def mandatoryRoots : Finset ℕ := ' + finset(mandatory),
        'def optionalRoots : Finset ℕ := ' + finset(optional),
        'def rootExceptions : Finset ℕ := ' + finset(exceptions), '',
        'theorem optional_roots_diff : optionalRoots \\ mandatoryRoots = optionalRoots := by decide', '',
        'theorem core_budget_spent : 3 ^ spent ∣ ∏ q ∈ core.toFinset, (q + 1) := by',
        '  decide', '',
        'theorem budget_partition : spent + tokens = 7 := by decide', '',
        'theorem mandatory_roots_in_core : mandatoryRoots ⊆ core.toFinset := by decide', '',
        'theorem mandatory_roots_three : ∀ p ∈ mandatoryRoots, 3 ∣ p + 1 := by decide', '',
        'theorem mandatory_roots_smooth : ∀ p ∈ mandatoryRoots,',
        '    ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3 := by',
        '  intro p hp',
    ]
    lines += membership_cases('mandatoryRoots', mandatory, 'hp')
    for p in mandatory:
        a, b = two_three(p)
        lines.append(f'  · exact smooth_of_two_three (a := {a}) (b := {b}) (by norm_num)')
    lines += ['',
        'theorem optional_roots_ge_one : ∀ p ∈ optionalRoots \\ mandatoryRoots, 1 ≤ beta p := by',
        '  intro p hp',
    ]
    if optional:
        lines.append('  have hpF := (mem_sdiff.mp hp).1')
        lines += membership_cases('optionalRoots', optional, 'hpF')
        lines += [f'  · norm_num [bv_{p}]' for p in optional]
    else:
        lines.append('  simp [optionalRoots] at hp')
    lines += ['',
        'theorem exceptional_root_le_one : ∀ p ∈ rootExceptions,',
        '    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1 := by',
        '  intro p hp hpG hpF',
    ]
    lines += membership_cases('rootExceptions', exceptions, 'hp')
    for p in exceptions:
        if p in mandatory:
            lines.append('  · exact False.elim (hpG (by decide))')
        elif p in optional:
            lines.append('  · exact False.elim (hpF (by decide))')
        else:
            lines.append(f'  · norm_num [bv_{p}]')
    values = sorted(set(mandatory) | set(optional) | MERSENNE)
    simplifiers = ', '.join(['mandatoryRoots', 'optionalRoots', 'rho'] + ['bv_' + str(p) for p in values])
    lines += ['',
        'theorem root_cap :',
        '    (∏ p ∈ mandatoryRoots, beta p) * (∏ p ∈ optionalRoots \\ mandatoryRoots, beta p) *',
        '      beta 31 * beta 127 * beta 8191 * (32768 / 32767) <',
        '        (1601 / 1000 : ℚ) * rho ^ 7 := by',
        '  rw [optional_roots_diff]',
        '  norm_num [' + simplifiers + ']', '',
        'theorem contradiction : NumericalCase seedForbid core noSupplier := by',
        '  intro b R hR hdiv hlower hforbid hcore hnoSupplier',
        '  have ctx0 : CaseContext R seedForbid core noSupplier tokens :=',
        '    case_context_of_divisibility R b seedForbid core noSupplier spent tokens',
        '      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier',
        '  have ctx : CaseContext R forbid core noSupplier tokens := extend_context ctx0',
        '  have h7 : 7 ∉ R := hforbid 7 (by decide)',
        '  have h17 : 17 ∉ R := hforbid 17 (by decide)',
        '  have hmajor : ∀ p ∈ R, weighted_factor rho p ≤ beta p :=',
        '    fun p hp => (bounds ctx p hp).1',
        '  have hupper : ∀ p ∈ R, beta p ≤ default_potential rho p :=',
        '    fun p hp => (bounds ctx p hp).2',
        '  have hGR : mandatoryRoots ⊆ R := by',
        '    intro p hp',
        '    exact hcore (mandatory_roots_in_core hp)',
        '  have hdisjoint : Disjoint R forbid.toFinset := by',
        '    apply disjoint_left.mpr',
        '    intro p hp hpf',
        '    exact ctx.absent p hp (by simpa using hpf)',
        '  have hdefault : ∀ p ∈ R, 3 ∣ p + 1 →',
        '      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3) →',
        '      p ∉ rootExceptions → default_potential rho p ≤ 1 := by',
        '    intro p hp hp3 hleaf hpE',
        '    exact ' + default_theorem + ' (hR p hp).1 (hR p hp).2.1',
        '      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE',
        '  have hthree : ∀ p ∈ R, 3 ∣ p + 1 →',
        '      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3) →',
        '      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1 := by',
        '    intro p hp hp3 hleaf hpG hpF',
        '    exact three_root_le_one_of_finite_exceptions',
        '      (G := mandatoryRoots) (F3 := optionalRoots) (E := rootExceptions)',
        '      hupper hdisjoint',
        '      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)',
        '      hdefault hp hp3 hleaf hpG hpF',
        '  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta',
        '    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR',
        '    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one',
        '    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap',
        '', 'end ' + namespace, '',
    ]
    source = '\n'.join(lines).replace('\\\\', '\\')
    return source, {
        'case': name, 'rho': str(rho), 'mandatory_roots': mandatory,
        'optional_roots': optional, 'default_exceptions': exceptions,
        'weighted_root_cap': str(cap), 'abundance_cap': str(cap / rho ** 7),
        'required_threshold': '1601/1000',
        'finite_check': 'Generation assertions only; Lean checking remains required.',
    }


def main():
    OUTPUT.mkdir(exist_ok=True)
    index = json.loads((INPUT / 'index.json').read_text())
    manifest = []
    for item in index:
        input_file = INPUT / (item['case'] + '.json')
        data = json.loads(input_file.read_text())
        source, entry = generate(data)
        output_file = OUTPUT / ('Case_' + item['case'] + '.lean')
        output_file.write_text(source)
        entry.update({
            'input_file': str(input_file.relative_to(HERE)),
            'input_sha256': hashlib.sha256(input_file.read_bytes()).hexdigest(),
            'source_file': str(output_file.relative_to(HERE)),
            'source_sha256': hashlib.sha256(output_file.read_bytes()).hexdigest(),
            'source_bytes': output_file.stat().st_size,
        })
        manifest.append(entry)
        print(item['case'], 'G=', entry['mandatory_roots'], 'F3=', entry['optional_roots'])
    (OUTPUT / 'generation-manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    print('Generated', len(manifest), 'case completion wrappers; no Lean check was run.')


if __name__ == '__main__':
    main()
