"""Prepare an honest diagnostic target without changing canonical source files."""

from pathlib import Path
import hashlib
import json

base = Path(__file__).resolve().parent
proof_path = base / 'Proof.lean'
proof = proof_path.read_text()
canonical_path = base / 'canonical-sources/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.lean'
target_bytes = canonical_path.read_bytes()
target_blob = hashlib.sha1(b'blob ' + str(len(target_bytes)).encode() + b'\0' + target_bytes).hexdigest()
assert target_blob == 'c097cbc40af522611a9070e7ac8e7dc70b0226f6'
target = target_bytes.decode()
old_target = 'OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H1'
check_target = 'OMA.Candidate13Check.H1'
h1 = target[target.index('def H1 : Prop :='):target.index('def H2 : Prop :=')].rstrip()
assert proof.count(old_target) == 2
body = proof[proof.index('\n') + 1:].lstrip('\n')
body = body.replace(old_target, check_target).replace('/-!', '/-')
assert body.count('theorem OMA.solution :') == 1
body = body.replace('theorem OMA.solution :', 'theorem OMA.Candidate13Check.checkedSolution :')
header = (
    'import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1\n\n'
    '/-! Independent check using the actual canonical ancestor3.\n'
    'The exact official import gate remains separate. H1 below is copied literally\n'
    'from the registered reduction into a fresh diagnostic namespace. -/\n\n'
    'namespace OMA.Candidate13Check\n\n' + h1 +
    '\n\nend OMA.Candidate13Check\n\n'
)
trailer = (
    '\n#print axioms OMA.RobThirteenTwentyThree.normalized_thirteen_twenty_three\n'
    '#print axioms OMA.Candidate13Check.checkedSolution\n'
)
harness = header + body + trailer
out = base / 'IndependentCheck.lean'
out.write_text(harness)
recovered = body.replace(check_target, old_target).replace(
    'theorem OMA.Candidate13Check.checkedSolution :', 'theorem OMA.solution :')
assert recovered == proof[proof.index('\n') + 1:].lstrip('\n').replace('/-!', '/-')
metadata = {
    'status': 'prepared-not-compiled',
    'source_proof': str(proof_path),
    'source_proof_sha256': hashlib.sha256(proof.encode()).hexdigest(),
    'harness': str(out),
    'harness_sha256': hashlib.sha256(harness.encode()).hexdigest(),
    'exact_h1_body_sha256': hashlib.sha256(h1.encode()).hexdigest(),
    'official_target_git_blob_sha': target_blob,
    'import': 'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1',
    'transformations': [
        'Replace the later reduction import with actual canonical ancestor3',
        'Copy literal target H1 into fresh OMA.Candidate13Check namespace',
        'Remap only the two target type references to that fresh namespace',
        'Rename the check endpoint and append two axiom reports',
        'Convert secondary module-doc markers to ordinary comments',
    ],
    'proof_bodies_unchanged': True,
    'canonical_namespaces_stubbed_or_aliased': False,
    'compiler_invoked': False,
}
(base / 'independent-check-preparation.json').write_text(json.dumps(metadata, indent=2) + '\n')
print(json.dumps(metadata, indent=2))
