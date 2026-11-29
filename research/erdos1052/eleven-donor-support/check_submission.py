"""Strict full-body Lean check of the exact canonical H1, plus axiom audit."""
from pathlib import Path
import hashlib
import json
import os
import resource
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def main():
    manifest = json.loads((HERE / 'submission-manifest.json').read_text())
    source = Path(manifest['path'])
    body = source.read_text()
    assert hashlib.sha256(body.encode()).hexdigest() == manifest['sha256']
    checked = HERE / 'FullCheck.lean'
    checked.write_text(body + '\n#print axioms OMA.solution\n')
    command = [str(ROOT / 'lean-home/bin/lake'), 'env', 'lean', '--threads=1',
               '--memory=7168', '-DwarningAsError=true', str(checked)]
    env = os.environ.copy()
    env['ELAN_HOME'] = str(ROOT / 'lean-home')
    start = time.monotonic()
    log = HERE / 'full-check.log'
    with log.open('w') as output:
        result = subprocess.run(command, cwd=ROOT / 'event142_formal_env', env=env,
                                stdout=output, stderr=subprocess.STDOUT, timeout=1800)
    lines = log.read_text().splitlines()
    diagnostics = [line for line in lines if ': error:' in line or ': warning:' in line]
    reports = [line for line in lines if 'depends on axioms:' in line]
    standard_report = "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
    receipt = {
        'target': manifest['target'], 'command': command,
        'exit_code': result.returncode,
        'elapsed_seconds': round(time.monotonic() - start, 6),
        'maxrss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
        'source_bytes': source.stat().st_size,
        'checked_source_sha256': hashlib.sha256(checked.read_bytes()).hexdigest(),
        'axiom_reports': reports, 'diagnostics': diagnostics,
        'passed': result.returncode == 0 and not diagnostics and reports == [standard_report],
    }
    (HERE / 'full-verification.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))
    print(log.read_text())


if __name__ == '__main__':
    main()
