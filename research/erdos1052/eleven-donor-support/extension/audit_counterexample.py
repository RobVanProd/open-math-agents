"""Independent standard-library audit of the extension obstruction and bound direction."""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt, prod
from pathlib import Path
import datetime, hashlib, json, subprocess, sys, time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
start = time.monotonic()
replay = subprocess.run([sys.executable, str(HERE/'verify_counterexample.py')],
                        capture_output=True, text=True, timeout=30)
assert replay.returncode == 0, replay.stderr
d = json.loads(replay.stdout)

def trial_factors(n):
    out = Counter()
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] += 1
            n //= p
        p += 1
    if n > 1:
        out[n] += 1
    return out

def trial_prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n)+1))

R = d['support']
core = d['core']
assert R == sorted(set(core + [463, 487, 733]))
assert all(trial_prime(p) for p in R)
forbidden = {2, 3, 7, 17, 67, 83, 331, 661}
assert not set(R) & forbidden
fs = Counter()
for p in R:
    fs.update(trial_factors(p+1))
assert fs == Counter({int(p): e for p, e in d['successor_product_factorization'].items()})
lhs = prod(p+1 for p in R)
rhs_primes = prod(R)
assert lhs == int(d['successor_product'])
assert rhs_primes == int(d['prime_product'])
assert fs[2] == d['b'] == 43 and fs[3] == 7
assert (2**43 * 3**7 * rhs_primes) % lhs == 0
assert (2**43 * 3**7 * rhs_primes) // lhs == int(d['divisibility_quotient'])
abundance = Q(lhs, rhs_primes)
C, F = Q(6561,4096), Q(11778,11777)
T = C / F
assert C == Q(2*6561,8192)
assert T == Q(25756299,16080896)
assert abundance == Q(d['abundance']) > C > T
assert sum(trial_factors(p+1)[3] for p in core) == 7
assert max(core) < 11777

initial = json.loads((HERE/'fullcore_initial.json').read_text())
tail = Q(2**32, 2**32-6)
assert prod(Q(v) for p,v in initial['fullroot_values']) * tail == Q(initial['fullroot_cap'])
assert Q(initial['fullroot_cap']) * F == Q(initial['fullroot_restored'])
probes = json.loads((HERE/'forcing_probes.json').read_text())
omissions = []
for r in probes:
    if r['extra'] or r['absent'] not in [[463],[487],[733]]:
        continue
    U = Q(r['upper'])
    restored = Q(r['restored'])
    assert prod(Q(v) for p,v in r['roots']) * tail == U
    assert restored == U * F
    assert (U < T) == (restored < C) == r['below_goal'] == False
    assert U > T and restored > C
    omissions.append({'omitted':r['absent'][0], 'residual_upper':str(U),
                      'restored_upper':str(restored), 'above_limiting_threshold':True})
assert len(omissions) == 3

manifest = json.loads((HERE.parent/'canonical/source-manifest.json').read_text())
record = next(x for x in manifest['sources'] if x['official_path']==manifest['target_path'])
source = Path(record['local_source'])
source_sha = hashlib.sha256(source.read_bytes()).hexdigest()
assert source_sha == 'a1c5e0c9695e99e35688b10121df454c084626530b58b36b87e01ecb6ca1933d'
text = source.read_text()
assert 'def H3 : Prop :=' in text
assert '(2^a+1)*8192*((s+1)*X) = 2^(a+1)*6561*(s*Y)' in text

receipt = {
    'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'elapsed_seconds':round(time.monotonic()-start,3),
    'original_verifier_exit_code':replay.returncode,
    'independent_primality_and_factorization':'Elementary trial division of each prime and successor; no SymPy used in the independent pass.',
    'counterexample_verified':True, 'support_count':len(R), 'b':43, 'ternary_budget':7,
    'counterexample_abundance':str(abundance),
    'unitary_limit_C':str(C), 'source_restore_F':str(F), 'limiting_residual_threshold_T':str(T),
    'finite_exponent_residual_lower':'T * 2^a/(2^a+1), not T',
    'bound_direction':'A residual upper bound U implies a restored upper bound F*U. An exact source-stripped balance implies the residual lower bound T*2^a/(2^a+1).',
    'sufficient_gap':'U < T implies (T-U)*2^a <= U, hence a uniform upper bound on a.',
    'omission_results':omissions,
    'canonical_source':{'path':str(source),'sha256':source_sha,'url':record['official_url']},
    'scope':'The finite support is not a unitary-perfect example. Failure of these computed omission estimates does not establish failure of all sharper estimates.',
    'lean_compiler_executed':False,
    'report_sha256':hashlib.sha256((HERE/'REPORT.md').read_bytes()).hexdigest(),
    'audit_script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
}
(HERE/'verification-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'counterexample_verified':True,'omissions_checked':len(omissions),
                  'finite_lower':receipt['finite_exponent_residual_lower'],
                  'receipt':str(HERE/'verification-receipt.json'),
                  'report_sha256':receipt['report_sha256'],
                  'elapsed_seconds':receipt['elapsed_seconds']},indent=2))
