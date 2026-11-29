"""Run only after the root agent grants the single Lean compiler slot.

Compile the pinned, unchanged canonical source queue in dependency order.
Canonical dependencies use the official checker's default warning policy;
the submission itself still needs its separate strict check and axiom audit.
"""

from pathlib import Path
import hashlib
import json
import os
import resource
import signal
import subprocess
import time

here = Path(__file__).resolve().parent
root = here.parents[2]
queue = json.loads((here / 'compile-queue.json').read_text())
env = os.environ.copy()
env['ELAN_HOME'] = str(root / 'lean-home')
env['LEAN_NUM_THREADS'] = '1'
receipts = []
started_all = time.monotonic()
for i, item in enumerate(queue, 1):
    source = Path(item['source'])
    assert hashlib.sha256(source.read_bytes()).hexdigest() == item['sha256']
    output = Path(item['olean'])
    output.parent.mkdir(parents=True, exist_ok=True)
    log = here / ('canonical-sequential-8192-' + str(i) + '.log')
    cmd = [str(root / 'lean-home/bin/lake'), 'env', 'lean', '--threads=1', '--memory=8192',
           '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-DElab.async=false',
           '-o', str(output), str(source)]
    started = time.monotonic()
    timed_out = False
    with log.open('w') as stream:
        proc = subprocess.Popen(cmd, cwd=root / 'event142_formal_env', env=env,
                                stdout=stream, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            rc = proc.wait(timeout=1200)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(proc.pid, signal.SIGKILL)
            rc = proc.wait()
    content = log.read_text()
    rec = {**item, 'command': cmd, 'exit_code': rc, 'timed_out': timed_out,
           'elapsed_seconds': round(time.monotonic() - started, 6),
           'maxrss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
           'diagnostics': [line for line in content.splitlines()
                           if ': error:' in line or ': warning:' in line or 'PANIC' in line or 'exception' in line or 'memory consumption' in line],
           'log': str(log), 'source_unchanged': hashlib.sha256(source.read_bytes()).hexdigest() == item['sha256'],
           'olean_exists': output.exists()}
    if output.exists():
        rec['olean_sha256'] = hashlib.sha256(output.read_bytes()).hexdigest()
    receipts.append(rec)
    (here / 'compile-sequential-8192-results.json').write_text(json.dumps(
        {'steps': receipts, 'elapsed_seconds': round(time.monotonic() - started_all, 6)}, indent=2) + '\n')
    print(json.dumps(rec), flush=True)
    if rc != 0:
        raise SystemExit(1)
