"""Freeze and strictly check complete concrete cases, one Lean process at a time."""
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import os
import resource
import re
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ENVIRONMENT = ROOT / 'event142_formal_env'
COMMON = ENVIRONMENT / 'E11Common.lean'
COMMON_OLEAN = ENVIRONMENT / '.lake/build/lib/lean/E11Common.olean'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def clean(source):
    return '\n'.join(line for line in source.splitlines()
                     if not line.startswith('import ')).replace('/-!', '/-')


def main():
    available = [item['case'] for item in json.loads(
        (HERE / 'numeric/certificates/index.json').read_text())]
    selected = sys.argv[1:] or available
    assert all(name in available for name in selected)
    assert len(selected) == len(set(selected))
    run_id = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S')
    output = HERE / 'finishes/checks' / run_id
    output.mkdir(parents=True)
    common_source = COMMON.read_bytes()
    common_olean = COMMON_OLEAN.read_bytes()
    (output / 'Common.snapshot.lean').write_bytes(common_source)
    linear_file = HERE / 'cases/LinearWitness.lean'
    linear_source = linear_file.read_bytes() if linear_file.exists() else None
    if linear_source is not None:
        (output / 'LinearWitness.snapshot.lean').write_bytes(linear_source)
    manifest = {
        'run_id': run_id, 'started_at': datetime.now(timezone.utc).isoformat(),
        'common_source_sha256': sha(common_source),
        'common_olean_sha256': sha(common_olean),
        'compiler_options': ['--threads=1', '--memory=7168', '-DwarningAsError=true'],
        'assembly': 'Full numeric and completion source bodies under import E11Common; module comments normalized.',
        'status': 'prepared', 'selected_cases': selected, 'cases': [],
        'linear_helper_sha256': sha(linear_source) if linear_source is not None else None,
    }
    # Freeze every selected pair before invoking Lean.
    for name in selected:
        numeric_file = HERE / 'cases' / ('Case_' + name + '.lean')
        finish_file = HERE / 'finishes' / ('Case_' + name + '.lean')
        numeric = numeric_file.read_bytes()
        finish = finish_file.read_bytes()
        header = 'import E11Common\n\n/-! Complete numerical and final contradiction certificate for ' + name + '. -/\n\n'
        helper = clean(linear_source.decode()) + '\n\n' if linear_source is not None else ''
        combined = header + helper + clean(numeric.decode()) + '\n\n' + clean(finish.decode())
        combined += '\n\n#print axioms E11Forest.Case_' + name + '.contradiction\n'
        harness = output / ('CheckCase_' + name + '.lean')
        harness.write_text(combined)
        manifest['cases'].append({
            'case': name, 'numeric_source': str(numeric_file),
            'numeric_sha256': sha(numeric), 'numeric_bytes': len(numeric),
            'finish_source': str(finish_file), 'finish_sha256': sha(finish),
            'finish_bytes': len(finish), 'harness': str(harness),
            'harness_sha256': sha(harness.read_bytes()), 'status': 'prepared',
        })
    manifest_file = output / 'batch-verification.json'
    pointer_file = HERE / 'finishes/checks/latest-batch.json'

    def save():
        manifest_file.write_text(json.dumps(manifest, indent=2) + '\n')
        pointer_file.write_text(json.dumps({
            'run_id': run_id, 'manifest': str(manifest_file), 'status': manifest['status'],
            'passed': sum(case['status'] == 'passed' for case in manifest['cases']),
            'selected': len(selected),
        }, indent=2) + '\n')

    save()
    env = os.environ.copy()
    env['ELAN_HOME'] = str(ROOT / 'lean-home')
    for number, case in enumerate(manifest['cases'], 1):
        assert sha(COMMON.read_bytes()) == manifest['common_source_sha256'], 'Common source changed during batch'
        assert sha(COMMON_OLEAN.read_bytes()) == manifest['common_olean_sha256'], 'Common olean changed during batch'
        command = [str(ROOT / 'lean-home/bin/lake'), 'env', 'lean'] + manifest['compiler_options'] + [case['harness']]
        log = output / ('Case_' + case['case'] + '.log')
        print(f"Checking {number}/{len(selected)} {case['case']}", flush=True)
        case['started_at'] = datetime.now(timezone.utc).isoformat()
        start = time.monotonic()
        with log.open('w') as out:
            try:
                result = subprocess.run(command, cwd=ENVIRONMENT, env=env,
                                        stdout=out, stderr=subprocess.STDOUT, timeout=600)
                exit_code, stop_reason = result.returncode, None
            except subprocess.TimeoutExpired:
                exit_code, stop_reason = None, '600-second wall timeout'
        text = log.read_text()
        lines = text.splitlines()
        reports = re.findall(r"'[^']+' depends on axioms: \[[^\]]*\]", text, re.S)
        diagnostics = [line for line in lines if ': error:' in line or ': warning:' in line]
        axioms_allowed = len(reports) == 1 and all(
            {atom.strip() for atom in line.rsplit('[', 1)[1].rstrip(']').split(',')} <= ALLOWED_AXIOMS
            for line in reports)
        passed = exit_code == 0 and not diagnostics and axioms_allowed
        case.update({
            'status': 'passed' if passed else 'failed', 'command': command,
            'finished_at': datetime.now(timezone.utc).isoformat(),
            'elapsed_seconds': round(time.monotonic() - start, 3),
            'exit_code': exit_code, 'stop_reason': stop_reason, 'log': str(log),
            'maxrss_kib_so_far': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
            'axiom_reports': reports, 'diagnostics': diagnostics,
            'all_reported_axioms_allowed': axioms_allowed,
        })
        manifest['status'] = 'running' if passed else 'failed'
        save()
        print(json.dumps({key: case[key] for key in
                          ['case', 'status', 'elapsed_seconds', 'exit_code',
                           'all_reported_axioms_allowed']}), flush=True)
        if not passed:
            print(log.read_text()[:22000], flush=True)
            print('Batch stopped at first failure. Receipt:', manifest_file, flush=True)
            return 1
    manifest['status'] = 'passed'
    manifest['finished_at'] = datetime.now(timezone.utc).isoformat()
    save()
    print('All selected cases passed. Receipt:', manifest_file, flush=True)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
