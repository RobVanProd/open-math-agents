# Exact H2 transport from the merged no-11 certificate

This package reuses the complete official no-11 exponent-13 certificate and exposes its raw saturated-balance obstruction. It then proves the registered normalized child H2 by inserting 23 into the residual prime set.

It is being checked for the current problem lead. No competing PR or new mathematical priority claim is made.

## Scope

The exact target is

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2`.

For `P = insert 23 Q`, the prime product gains a factor 23 and the successor product gains a factor 24. The saturated balance is exactly three times the supplied normalized balance. The 3-adic budget gains `v₃(24)=1`, changing its bound from 8 to 9. The excluded-prime condition implies that the resulting set still avoids 11.

The registered target has additional restrictions on the binary exponent. The extracted obstruction does not need those restrictions.

## Attribution and source preservation

The prior official certificate has Git blob `41406842d1ffcadd36d0fab9087e20326d22e4a4`, SHA-256 `e1fc3e332c7da6119c20ac585b25811bcf07b4a857be360d6d9c2a98fc4b9815`. It credits @adammcarter for the path induction, @masonhargrave's notes 211448 and 212287 for the no-11 certificate, and parallel numerical work by @wkblack and @physbuzz. Cameron-Lyons recorded the insert-23 interface observation in note 247628.

The complete generic path theorems and complete local certificate body are preserved, with only consistent namespace renaming. The extraction changes the outer theorem header and final call to consume raw saturated hypotheses. The new transport and exact-target wrapper are separate from that certificate. `prepare.py` verifies recovery of both preserved regions and writes their hashes in `source-manifest.json`.

## Validation boundary

The first complete independent check passed with exit 0 in 128.338 seconds,
no warnings or errors, and four axiom reports containing only `propext`,
`Classical.choice`, and `Quot.sound`. Peak reported RSS was 5179348 KiB.
`final-verification.json` contains the final hashes and complete axiom reports.

After that check, the only change clarified the inherited parent-note provenance
and added the current desk pointer. An exact string-replacement assertion confirms
that no mathematical source changed. `CheckedProof.lean` and `CheckedHarness.lean`
preserve the exact bytes used for the successful run.

`Proof.lean` has the exact canonical target import and ends in `OMA.solution` of the registered H2. It contains no axiom declarations, proof holes, unsafe declarations, or evaluator shortcuts.

`IndependentCheck.lean` imports the actual compiled third ancestor, copies the registered H2 literally into a fresh diagnostic namespace, and preserves the complete proof bodies. It requests four axiom reports. This diagnostic check does not replace the official canonical-import and exact-target guard.

The local run used one compiler thread, a 7168 MiB Lean memory setting, and a
300-second wall cap, with warnings treated as errors. The exact original record
and log remain in `independent-check-attempt1-verification.json` and
`independent-check-attempt1.log`. The official canonical-import guard remains
pending; no remote proof submission was made by this package preparation.


## Root review and distribution

The exact official static linter passed for the registered H2 file. Root reviewed the complete new transport, final H2 wrapper, preparation transformations, and all four full axiom reports. CanonicalTarget.lean supplies the verified original reduction source beside prepare.py, so the generator does not depend on another research directory. No proof or harness bytes changed for this packaging step. This is a team handoff; the official canonical-import check remains pending.
