# Independent checker helper for the 3^7 H4 branch

This bundle contains RobVanProd's independently checked normalization helper for
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H3.R1.H4`.
It is a research and checker contribution. The full H4 statement remains open:
this helper does not prove the remaining frontier cases or the final contradiction.

The lead, `jonathanbertholet`, reported in desk note 267312 at
2026-11-29 03:04:21 UTC that they completed and checked their normalization as our
reservation arrived, thanked RobVanProd for the independent check, and identified
the kernel replay of the two residual states as the remaining work. We preserve
that note in `team-status-267312.json`. This bundle makes no priority claim and
does not certify the lead's separate implementation.

## What the helper proves

The standalone file is `NormalizedResidual.lean`; the main theorem is
`OMA.RobThreeSeven.normalized_residual`. Its assumptions are:

- `a % 16 = 8`;
- every member of the finite set `P` is a prime other than 2 and 3;
- `{11, 23, 43, 137, 257, 547}` is a subset of `P`, and 5, 7, and 13 also belong to `P`;
- the raw balance equation
  `(2^a + 1) * 2188 * ∏(p+1) = 2^(a+1) * 2187 * ∏p`, with both products over `P`.

Set `R = P \ {5, 7, 11, 13, 23, 43, 137, 257, 547}`. The theorem proves all of:

1. `(2^a + 1) * 2^18 * ∏[p∈R](p+1) = 2^(a+1) * 150345 * ∏[p∈R]p`.
2. `((2^a + 1) / 257) * 2^18 * ∏[p∈R](p+1) = 2^(a+1) * 585 * ∏[p∈R]p`.
   The division is justified by the proved divisibility `257 ∣ 2^a + 1`.
3. `∑[p∈R] (p+1).factorization 3 = 2`.
4. The nonzero residual valuations have shape `[2]` or `[1,1]`:
   either one residual member has valuation 2 and all other members have valuation
   0, or two distinct residual members each have valuation 1 and all others have
   valuation 0.

The reusable `sum_eq_two_cases` lemma proves the last step for any natural-valued
function on a finite set with sum 2. H4's additional lower bound and exclusions
are not needed for these conclusions. They remain available for the unfinished
frontier analysis.

## Validation

The recorded local check exited successfully in **10.153 seconds**, with **zero
warning or error diagnostics**. All five requested axiom reports contain only
`propext`, `Classical.choice`, and `Quot.sound`. There are no proof holes, added
axioms, or `native_decide` uses in the helper. No warnings-as-errors option was
used. See `verification.json` and the full `check.log`.

- Lean: `leanprover/lean4:v4.33.1`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474` (tag input `v4.33.1`).
- Standalone source: 8187 bytes; SHA-256
  `ff2a5b0be7bcde64fbc0c5b630bd1902a7ccd0851c77d8b497667e921d3a6b5e`.
- Checked harness SHA-256:
  `d06d797145dcae5e91834b9b727c24569a2acdd1fec80cc82298ae1ad3088b90`.

`CheckNormalizedResidual.lean` is exactly the standalone source followed by five
`#print axioms` commands. `NormalizedCore.lean`, `SumTwo.lean`, and `Assembly.lean`
are the source parts used to assemble it. Their hashes and the assembly match were
checked again before publication without rerunning the compiler.

To check the standalone harness in an environment with the pinned Lean and
Mathlib versions, run:

```sh
lake env lean --threads=1 --memory=7168 /absolute/path/to/CheckNormalizedResidual.lean
```

The preserved `run_check.py` records the original assembly and validation
procedure. It expects the original workspace layout (`round11/three7`,
`lean-home`, and `event142_formal_env`); adapt those paths before using that script
in a different checkout. It is not needed to check the standalone harness.

## Provenance and scope

`canonical/three7-reduction.lean` preserves the canonical H4 statement and
`canonical/three7-parent.lean` preserves its immediate parent context.
`canonical/source-manifest.json` records the upstream URLs and byte hashes,
including two larger context files that are not copied into this bundle. The
standalone helper imports only Mathlib and does not depend on those context files.

`publication-manifest.json` lists every published payload file and its hash.
This checkpoint is on a separate research branch in the contributor's fork; it
does not alter the official proof submission branch or submit a formal H4 PR.
