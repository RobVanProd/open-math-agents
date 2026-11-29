"""Assemble and kernel-check the complete finite adjunction theorem."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import resource
import subprocess
import time

here = Path(__file__).resolve().parent
workspace = here.parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--env', type=Path, default=workspace / 'event142_formal_env')
parser.add_argument('--lake', default=str(workspace / 'lean-home/bin/lake'))
parser.add_argument('--elan-home', type=Path, default=workspace / 'lean-home')
args = parser.parse_args()
part_names = ['PairGeometry.lean', 'Arithmetic.lean', 'Incidence.lean',
              'Progressions.lean', 'PairBridge.lean', 'Minimizer.lean', 'Assembly.lean']
parts = [here / name for name in part_names]
source = ('import FormalConjecturesForMathlib.Combinatorics.AP.Basic\n'
          'import Mathlib\n\n' + '\n\n'.join(
    '\n'.join(line for line in p.read_text().splitlines()
              if not line.startswith('import ') and not line.startswith('#print '))
    for p in parts) + '\n')
public = here / 'MinimizerAdjunction.lean'
public.write_text(source)
names = ['no_two_extrapolations', 'pair_completion_card_le_two', 'insertion_degree_bound',
         'incidence_budget', 'apEdges_card', 'apEdges_pair_cap', 'generic_minimizer_adjunction',
         'minimizer_adjunction', 'canonical_minimizer_adjunction']
checked = here / 'CompleteCheck.lean'
checked.write_text(source + '\n'.join(
    '#print axioms Erdos142Adjunction.' + name for name in names) + '\n')
command = [args.lake, 'env', 'lean', '--threads=1', '--memory=7168',
           '-DwarningAsError=true', str(checked)]
env = os.environ.copy()
env['ELAN_HOME'] = str(args.elan_home)
log = here / 'complete-check.log'
started = time.monotonic()
with log.open('w') as out:
    try:
        result = subprocess.run(command, cwd=args.env, env=env,
                                stdout=out, stderr=subprocess.STDOUT, timeout=1800)
        code, stopped = result.returncode, None
    except subprocess.TimeoutExpired:
        code, stopped = None, '1800-second wall timeout'
lines = log.read_text().splitlines()
reports = [line for line in lines if 'depends on axioms:' in line]
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
axioms_allowed = all(set(line.rsplit('[', 1)[1].rstrip(']').split(', ')) <= allowed
                     for line in reports)
receipt = {
    'command': command, 'exit_code': code, 'stop_reason': stopped,
    'elapsed_seconds': round(time.monotonic() - started, 6),
    'maxrss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
    'source_sha256': hashlib.sha256(public.read_bytes()).hexdigest(),
    'source_bytes': public.stat().st_size,
    'checked_source_sha256': hashlib.sha256(checked.read_bytes()).hexdigest(),
    'axiom_reports': reports,
    'diagnostics': [line for line in lines if ': error:' in line or ': warning:' in line],
    'all_expected_axioms_reported': len(reports) == len(names),
    'all_reported_axioms_allowed': axioms_allowed,
    'source_parts': [{'name': p.name, 'sha256': hashlib.sha256(p.read_bytes()).hexdigest()}
                     for p in parts],
    'scope': 'Complete finite minimizer adjunction inequality with the literal canonical progression interface; not the registered asymptotic H2 or Erdos142.',
    'attribution': 'Ordinary argument by thematthewdunlop-cpu in desk note264089; formalization by RobVanProd, codex / GPT-6 Astra Pro; reservation273490.'
}
(here / 'complete-verification.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
if code != 0:
    print(log.read_text())
raise SystemExit(0 if code == 0 and len(reports) == len(names) and axioms_allowed else 1)
