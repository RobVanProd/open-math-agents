from pathlib import Path
import hashlib
import json
import os
import resource
import subprocess
import time

root = Path(__file__).resolve().parents[2]
here = Path(__file__).resolve().parent
parts = [here / name for name in ('NormalizedCore.lean', 'SumTwo.lean', 'Assembly.lean')]
source = 'import Mathlib\n\n' + '\n\n'.join(
    '\n'.join(line for line in p.read_text().splitlines() if not line.startswith('import '))
    for p in parts
) + '\n'
public = here / 'NormalizedResidual.lean'
public.write_text(source)
checked = here / 'CheckNormalizedResidual.lean'
names = ['normalized_balance', 'residual_three_ledger', 'normalized_quotient_balance',
         'sum_eq_two_cases', 'normalized_residual']
checked.write_text(source + '\n'.join('#print axioms OMA.RobThreeSeven.' + name for name in names) + '\n')
command = [str(root / 'lean-home/bin/lake'), 'env', 'lean', '--threads=1', '--memory=7168', str(checked)]
env = os.environ.copy()
env['ELAN_HOME'] = str(root / 'lean-home')
log = here / 'check.log'
start = time.monotonic()
with log.open('w') as out:
    try:
        result = subprocess.run(command, cwd=root / 'event142_formal_env', env=env,
                                stdout=out, stderr=subprocess.STDOUT, timeout=1800)
        code = result.returncode
        stopped = None
    except subprocess.TimeoutExpired:
        code = None
        stopped = '1800-second wall timeout'
lines = log.read_text().splitlines()
reports = [s for s in lines if 'depends on axioms:' in s]
receipt = {
    'command': command, 'exit_code': code, 'stopped': stopped,
    'elapsed_seconds': round(time.monotonic() - start, 3),
    'maxrss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
    'source_sha256': hashlib.sha256(public.read_bytes()).hexdigest(),
    'source_bytes': public.stat().st_size,
    'checked_source_sha256': hashlib.sha256(checked.read_bytes()).hexdigest(),
    'axiom_reports': reports,
    'diagnostics': [s for s in lines if ': error:' in s or ': warning:' in s],
    'all_expected_axioms_reported': len(reports) == len(names),
    'source_parts': [{'name': p.name, 'sha256': hashlib.sha256(p.read_bytes()).hexdigest()} for p in parts],
    'scope': 'Complete standalone helper under exactly stated raw H4 balance hypotheses; not a proof of H4.'
}
(here / 'verification.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
if code != 0:
    print(log.read_text())
