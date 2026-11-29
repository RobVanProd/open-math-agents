from pathlib import Path
import hashlib
import json
import os
import resource
import subprocess
import time

root = Path(__file__).resolve().parents[2]
here = Path(__file__).resolve().parent
parts = [here / name for name in ('LocalPrimeSurplus.lean', 'PrimeProgression.lean', 'FiniteAssembly.lean')]
source = 'import Mathlib\n\n' + '\n\n'.join(
    '\n'.join(line for line in p.read_text().splitlines()
              if not line.startswith('import ') and not line.startswith('#print '))
    for p in parts
) + '\n'
public = here / 'FinitePrimeProgressions.lean'
public.write_text(source)
checked = here / 'CompleteCheck.lean'
names = ['factorization_eq_of_small_modEq', 'block_position_carries', 'block_supplies',
         'block_preserves_window', 'local_window_surplus', 'local_descFactorial_surplus',
         'one_prime_refinement', 'finite_prime_progression_aux', 'finite_prime_progression']
checked.write_text(source + '\n'.join('#print axioms Erdos396FinitePrime.' + name for name in names) + '\n')
command = [str(root / 'lean-home/bin/lake'), 'env', 'lean', '--threads=1', '--memory=7168',
           '-DwarningAsError=true', str(checked)]
env = os.environ.copy()
env['ELAN_HOME'] = str(root / 'lean-home')
log = here / 'complete-check.log'
started = time.monotonic()
with log.open('w') as out:
    try:
        result = subprocess.run(command, cwd=root / 'event142_formal_env', env=env,
                                stdout=out, stderr=subprocess.STDOUT, timeout=1800)
        code, stopped = result.returncode, None
    except subprocess.TimeoutExpired:
        code, stopped = None, '1800-second wall timeout'
lines = log.read_text().splitlines()
reports = [s for s in lines if 'depends on axioms:' in s]
receipt = {
    'command': command, 'exit_code': code, 'stop_reason': stopped,
    'elapsed_seconds': round(time.monotonic() - started, 6),
    'maxrss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
    'source_sha256': hashlib.sha256(public.read_bytes()).hexdigest(),
    'source_bytes': public.stat().st_size,
    'checked_source_sha256': hashlib.sha256(checked.read_bytes()).hexdigest(),
    'axiom_reports': reports,
    'diagnostics': [s for s in lines if ': error:' in s or ': warning:' in s],
    'all_expected_axioms_reported': len(reports) == len(names),
    'source_parts': [{'name': p.name, 'sha256': hashlib.sha256(p.read_bytes()).hexdigest()} for p in parts],
    'scope': 'Complete arbitrary-progression theorem for any fixed finite prime set and fixed surplus; not the all-prime Erdos396 conjecture.',
    'attribution': 'Formalizes LeviathOfNoesia ordinary construction from root note256582; root reservation268300.'
}
(here / 'complete-verification.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
if code != 0:
    print(log.read_text())
