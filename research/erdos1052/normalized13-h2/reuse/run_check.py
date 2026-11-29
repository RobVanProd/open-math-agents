"""Run the complete actual-ancestor proof with a bounded single compiler."""

import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import time

root = Path('/workspace/scratch/309835e6ff83')
folder = root / 'round9/normalized13-h2/reuse'
source = folder / 'IndependentCheck.lean'
log_path = folder / 'independent-check-attempt1.log'
record_path = folder / 'independent-check-attempt1-verification.json'
source_hash = hashlib.sha256(source.read_bytes()).hexdigest()
command = [
    str(root / 'lean-home/bin/lake'), 'env', 'lean',
    '--threads=1', '--memory=7168', '-DwarningAsError=true', '-DmaxErrors=1', str(source),
]
env = dict(os.environ)
env['ELAN_HOME'] = str(root / 'lean-home')
env['LEAN_NUM_THREADS'] = '1'
started = time.monotonic()
timed_out = False
with log_path.open('wb') as log:
    proc = subprocess.Popen(
        command, cwd=root / 'event142_formal_env', env=env,
        stdout=log, stderr=subprocess.STDOUT, start_new_session=True,
    )
    try:
        exit_code = proc.wait(timeout=300)
    except subprocess.TimeoutExpired:
        timed_out = True
        os.killpg(proc.pid, signal.SIGKILL)
        exit_code = proc.wait()
elapsed = time.monotonic() - started
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
log_text = log_path.read_text(errors='replace')
axiom_reports = [
    line for line in log_text.splitlines()
    if 'depends on axioms:' in line or 'does not depend on any axioms' in line
]
diagnostics = [
    line for line in log_text.splitlines()
    if 'error:' in line or 'warning:' in line or 'PANIC' in line
]
record = {
    'status': 'passed' if exit_code == 0 else ('wall-cap' if timed_out else 'failed'),
    'source': str(source), 'source_sha256': source_hash,
    'source_sha256_after': hashlib.sha256(source.read_bytes()).hexdigest(),
    'command': command, 'cwd': str(root / 'event142_formal_env'),
    'exit_code': exit_code, 'elapsed_seconds': round(elapsed, 3),
    'wall_cap_seconds': 300, 'memory_cap_mib': 7168, 'lean_num_threads': 1,
    'warnings_as_errors': True, 'timed_out': timed_out,
    'max_rss_kib': usage.ru_maxrss,
    'expected_axiom_reports': source.read_text().count('#print axioms'),
    'axiom_reports_count': len(axiom_reports), 'axiom_reports': axiom_reports,
    'diagnostics': diagnostics,
    'log': str(log_path),
}
record_path.write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record, indent=2))
