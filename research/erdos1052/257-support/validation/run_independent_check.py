"""Run the complete mathematical harness after explicit compiler-slot handoff."""

from pathlib import Path
import hashlib
import json
import os
import resource
import shutil
import signal
import subprocess
import time


ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "round9/h2/IndependentSupportCheck.lean"
LOG = ROOT / "round9/h2/independent-support-check.log"
RECORD = ROOT / "round9/h2/independent-support-check-verification.json"
COMMAND = [str(ROOT / "lean-home/bin/lake"), "env", "lean",
           "--threads=1", "--memory=7168", "--profile", "-DmaxErrors=3", str(SOURCE)]
if line_buffer := shutil.which("stdbuf"):
    COMMAND = [line_buffer, "-oL", "-eL", *COMMAND]
ENV = os.environ.copy()
ENV["ELAN_HOME"] = str(ROOT / "lean-home")
ENV["LEAN_NUM_THREADS"] = "1"

started = time.monotonic()
reason = None
with LOG.open("wb") as output:
    process = subprocess.Popen(COMMAND, cwd=ROOT / "event142_formal_env",
                               env=ENV, stdout=output, stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        process.wait(timeout=1800)
    except subprocess.TimeoutExpired:
        reason = "wall-cap-1800s"
        os.killpg(process.pid, signal.SIGTERM)
        try:
            process.wait(timeout=10)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
    except KeyboardInterrupt:
        reason = "interrupted"
        os.killpg(process.pid, signal.SIGTERM)
        try:
            process.wait(timeout=10)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()

usage = resource.getrusage(resource.RUSAGE_CHILDREN)
lines = LOG.read_text(errors="replace").splitlines()
diagnostics = [line for line in lines if "error:" in line or "warning:" in line]
reports = [line for line in lines if "depends on axioms" in line]
record = {
    "scope": "complete mathematical statement using actual ancestor3 and six unchanged proved helper bodies; exact official import guard remains separate",
    "source": str(SOURCE),
    "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    "command": COMMAND,
    "exit_code": process.returncode,
    "stop_reason": reason,
    "elapsed_seconds": round(time.monotonic() - started, 3),
    "resource_maxrss_kib": usage.ru_maxrss,
    "user_cpu_seconds": usage.ru_utime,
    "system_cpu_seconds": usage.ru_stime,
    "lean_threads": 1,
    "lean_allocation_cap_mib": 7168,
    "wall_cap_seconds": 1800,
    "axiom_reports": reports,
    "diagnostics": diagnostics,
    "log": str(LOG),
}
RECORD.write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(record, indent=2), flush=True)
raise SystemExit(process.returncode if process.returncode is not None else 1)
