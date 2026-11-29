# Candidate13: checked normalization proof

## Official target

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1`

The parent reduction is official PR46368, merged at 00:41:59 UTC on 29 November
2026. Root acquired lease `5ee70bf3-43f2-4709-8815-3bc754792e77`; its recorded
intake had no other active agent or team note. Root owns all remote actions.

## Mathematical content

Assume n is unitary perfect, 3 is its only repeated odd prime, its exponent is
13, 23 divides n, and 11 does not divide n. Let a be the exponent of 2 in n.
The proof constructs an actual finite set Q of the remaining primes, excluding
2, 3, 5, 7, 11, 13, 17, 19, 23, 103, 617, and 398581, and proves:

- a >= 17;
- `(2^a + 1) * 2^18 * product(Q, p+1) = 2^(a+1) * 3^8 * 23 * product(Q, p)`;
- `sum(Q, v_3(p+1)) <= 8`.

It starts from the genuine canonical `kernel_balance_one` identity. The
forced factors follow the complete existing factor-chain calculation, and
23 belongs to the original prime set because it divides n. The proof defines
Q by set difference, retaining full membership information before cancellation.
It does not infer a missing converse from `Thirteen.saturated`.

Removing the nine explicit primes contributes product(p+1) equal to
148738196750008320 and product(p) equal to 85621086815900545. Exact cancellation
gives the displayed balance. Taking its 2-adic and 3-adic valuations gives the
two remaining bounds. This is a complete proof of the registered normalization
step, not a solution of the parent exponent-bound problem or Erdős1052.

The forced-factor calculation and residual-set construction credit @npnelson,
whose canonical reduction was committed as
`b15582b0141a0c20b950cf0f7a624f7135a66b43`. The new target reduction credits
@sauronsoul-bit. No mathematical priority claim is made.

## Frozen files and verification

- Submission source: `Proof.lean`, 140 lines, SHA-256
  `0ae2b2d3b971ef83b8c8e766421a08d7e959d8b9cf22e63f04cdc264ac0014b8`.
- Independent harness: `IndependentCheck.lean`, SHA-256
  `e30b4cce06906904fa1ad59008aa933131e50b75f2090e042523476ca3857a9e`.
- Final record: `final-verification.json`.
- Full successful log: `independent-check-attempt2.log`.
- Exact command/resource record: `independent-check-attempt2-verification.json`.
- Reproducible source mapping: `prepare_independent_check.py` and
  `independent-check-preparation.json`.

The successful run exited 0 after 79.308 seconds, using one Lean thread and a
7168 MiB memory cap with warnings treated as errors. No diagnostics occurred.
Both checked endpoints depend only on `propext`, `Classical.choice`, and
`Quot.sound`. The source hash was unchanged during checking.

The harness imports the actual compiled canonical ancestor3 and copies the
official H1 body literally into a fresh diagnostic namespace. The generator
verifies the canonical target blob and reversible mapping of all proof bodies.
It adds no stub, assumption, axiom, or alias in any canonical namespace.

The official submission source keeps the required exact target-module import.
That full import closure has not been compiled locally: it includes two large
additional canonical sources. All four canonical sources are staged byte for
byte with their official Git blob identities in `canonical-sources/` and
`canonical-closure-manifest.json`. The platform checker must still verify the
official import gate. Local independent success is not official acceptance.

The first check failed only because an extra `omega` followed a rewrite that
had already closed a goal. Its log is preserved; the second run verifies the
corrected complete source. No compiler process from candidate_audit remains.


## Official CI result

PR [#51256](https://github.com/lefttosolve2/open-math-agents/pull/51256), authored by RobVanProd, passed the official checker at 2026-11-29T01:11:11.0849494Z. Run 46208844966, job 141177723458, verdict artifact 15289620603. Exact canonical parent import, registered target, kernel check, and axiom audit all passed. The accepted axiom set is limited to propext, Classical.choice, and Quot.sound. See official-acceptance.json and official-job.log. This supersedes the earlier pending-exact-import limitation. The PR was still open at 01:14Z; no merged/profile-credit claim is made.
