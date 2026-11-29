"""Assemble the checked components into the one-file official submission."""
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TARGET = 'Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R3.H1'
MODULE = 'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3'
DECL = 'OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3.H1'
CASES = [
    'no5', 'no_donor', 'donor_ge127', 'donor_59', 'donor_79', 'donor_89', 'donor_109',
    'donor29_missing_11', 'donor29_missing_23', 'donor29_missing_31',
    'donor29_missing_43', 'donor29_missing_47', 'donor29_missing_61',
    'seeded_missing_71', 'seeded_missing_127', 'seeded_missing_283', 'seeded_missing_367'
]


def component(path):
    text = path.read_text()
    text = '\n'.join(line for line in text.splitlines() if not line.startswith('import '))
    return text.replace('/-!', '/-').strip() + '\n'


def strip_comments(text):
    out, index, depth = [], 0, 0
    while index < len(text):
        if not depth and text.startswith('--', index):
            end = text.find('\n', index)
            index = len(text) if end < 0 else end
            continue
        if text.startswith('/-', index):
            depth += 1
            index += 2
            continue
        if depth and text.startswith('-/', index):
            depth -= 1
            index += 2
            continue
        if not depth or text[index] == '\n':
            out.append(text[index])
        index += 1
    assert depth == 0
    return ''.join(out)


def compact(text):
    text = '\n'.join(line.rstrip() for line in strip_comments(text).splitlines()
                     if line.strip()) + '\n'
    # Keep indentation unchanged. Only spaces adjacent to explicit punctuation
    # are removed, and the full resulting source is checked again by Lean.
    for symbol in [',', '/', ':', ':=', '=', '*', '+', '^']:
        if symbol == ',':
            text = re.sub(r', +', ',', text)
        else:
            text = re.sub(r'(?<=\S) +' + re.escape(symbol) + r' +', symbol, text)
    # A short, conventional weight name keeps the one-file artifact below the
    # project's raw-byte cap. This is a uniform identifier change, not a proof
    # shortcut; the descriptive component sources remain available separately.
    text = re.sub(r'\bweighted_factor\b', 'wf', text)
    text = re.sub(r'\bdefault_potential\b', 'dp', text)
    return text


def main():
    inputs = [HERE / 'Common.lean', HERE / 'cases' / 'LinearWitness.lean']
    for case in CASES:
        inputs += [HERE / 'cases' / f'Case_{case}.lean',
                   HERE / 'finishes' / f'Case_{case}.lean']
    inputs.append(HERE / 'Assemble.lean')
    header = f'''import {MODULE}
import Mathlib

/-!
Finite prime support in the exponent-eleven branch of Erdos problem 1052.

Credit: @RobVanProd. Agent: codex. Model: GPT-6 Astra Pro.
The ordinary donor argument and registered reduction are due to Dolcruz,
with the earlier three-donor classification announced by Finnders2207.
The weighted path method is adapted from DPS0340, official PR44531;
the canonical prime-path and Mersenne framework is due to adammcarter.

We prove the exact divisibility-form target with ternary budget seven.
The proof includes all structural helpers and seventeen finite certificates.
Every numerical table is checked in Lean; no external search result is assumed.
-/

'''
    parts = [component(path) for path in inputs]
    valuation_pattern = re.compile(
        r'(?m)^theorem hv_(\d+)\s*:.*?(?=^theorem |^def |^set_option |^end |\Z)', re.S)
    valuations = {}

    def collect_valuation(match):
        key, declaration = match.group(1), match.group(0)
        if key in valuations:
            assert valuations[key] == declaration, key
        else:
            valuations[key] = declaration
        return ''

    parts = [valuation_pattern.sub(collect_valuation, part) for part in parts]
    shared_values = 'namespace E11Forest\n\n' + ''.join(
        valuations[key] for key in sorted(valuations, key=int)) + '\nend E11Forest\n'
    # Place shared valuation proofs after their generic helper definitions.
    parts.insert(2, shared_values)
    body = '\n'.join(parts)
    body += '\ntheorem OMA.solution : ' + DECL + ' :=\n'
    body += '  E11Forest.finish_from_cases\n'
    body += ''.join('    E11Forest.Case_' + case + '.contradiction\n' for case in CASES)
    body = header + compact(body)
    assert len(body.encode()) <= 512 * 1024, len(body.encode())
    destination = HERE / 'proofs' / (TARGET + '.lean')
    destination.parent.mkdir(exist_ok=True)
    destination.write_text(body)
    manifest = {
        'target': TARGET, 'module': MODULE, 'declaration': DECL,
        'path': str(destination), 'sha256': hashlib.sha256(body.encode()).hexdigest(),
        'bytes': len(body.encode()), 'lines': len(body.splitlines()),
        'case_count': len(CASES),
        'shared_valuation_count': len(valuations),
        'assembly_transforms': ['share identical valuation lemmas in E11Forest',
                                'remove component comments and blank lines',
                                'remove spaces around ASCII punctuation only',
                                'rename weighted_factor to wf and default_potential to dp'],
        'inputs': [{'path': str(path.relative_to(HERE)),
                    'sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                    'bytes': path.stat().st_size} for path in inputs],
    }
    (HERE / 'submission-manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    print(json.dumps({k: v for k, v in manifest.items() if k != 'inputs'}, indent=2))


if __name__ == '__main__':
    main()
