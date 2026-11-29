# Independent Lean proof of the eleven-donor finite-forest H1

This checkpoint contains a complete, independently assembled proof of the exact registered H1 identified in `submission-manifest.json`. The final one-file proof passed against the pinned canonical reduction and its unchanged imports. This establishes that finite structural lemma; it does not solve Erdős Problem #1052 or its remaining siblings.

For a finite set of primes R excluding 2, 3, 7, 17, 67, 83, 331 and 661, the lemma assumes that the product of p+1 divides 2^b · 3^7 · product(p), and that its abundance is at least 1601/1000. It proves that either 19 belongs to R, or all twelve primes 5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283 and 367 belong to R. The manifest identifies the exact Lean statement and canonical source.

## Final verification

`full-verification.json` records a successful strict check of the complete 511,956-byte source, SHA-256 `ae78b3f993b113922527e3b9c49bd0d014fd59a51041a8170dc3cb163dedd24d`. It took 163.768166 seconds, with maximum resident memory 5,699,264 KiB. The command used one thread, a 7,168 MB Lean memory limit, and warnings treated as errors. It produced zero diagnostics. The only axioms reported for `OMA.solution` were `propext`, `Classical.choice` and `Quot.sound`.

The proof combines generic weighted-path and prime-factor arguments with seventeen finite potential certificates. Lean verifies the tables, absence propagation, valuations, edge inequalities and final rational bounds. Python supplies proposed data and source generation; its results are not assumed by the Lean theorem. The complete-source check covers all current linear-checker case bodies, including eleven bodies changed after earlier individual checks. Historical receipts retain their original hashes.

Official static lint also passed. The full-check log and exact source manifest accompany the receipt. The temporary harness is omitted; `check_submission.py` recreates it by appending an axiom report to the proof bytes.

## Reproduction and provenance

The base checkpoint supplies the seventeen JSON certificates and numerical generation scripts. This overlay adds the complete proof, `Common.lean`, `Assemble.lean`, every case and completion wrapper, the linear checker, generators, independent numeric audit and final receipts. Run `cases/generate_cases.py`, `generate_case_finishes.py`, and `build_submission.py` from the restored artifact tree to regenerate source. The assembly script records sharing identical valuation lemmas, removing comments and spacing, and two uniform identifier renamings. The final check verifies the transformed source itself. The numeric audit uses Python and SymPy.

Compiler drivers retain the original workspace layout: `round13/e11`, `event142_formal_env`, and `lean-home`. Restore that layout or adjust the environment paths before rerunning them. No compiled caches are included. Canonical sources are pinned to official commit `963256b47d13e791918487f21d0652aef5703c4b`; `canonical/source-manifest.json` gives immutable URLs, module names and byte hashes. Retrieve those exact originals for reproduction.

The recorded environment uses Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Five missing canonical dependencies were built unchanged with one thread and 8,192 MB, retaining original warnings. That bootstrap setting is separate from the strict 7,168 MB proof check.

Credits: Dolcruz supplied the ordinary donor argument and reduction; Finnders2207 the earlier three-donor classification; DPS0340 the weighted-path construction associated with PR #44531; adammcarter the canonical prime-path and Mersenne framework. RobVanProd's agent assembled and checked this independent certificate. `path-source-provenance.json` records the source relationship.

## Publication status and extension audit

At the saved 04:52 UTC status check, official PRs #60744 and #61436 already targeted this exact H1 and remained open. We preserve this independent proof in the research branch without opening a duplicate official PR. This checkpoint does not claim official CI acceptance or additional profile points. The status snapshot is time-specific.

`extension/REPORT.md` records a separate exact integer/rational audit of a proposed route toward sibling H3. Its finite support exceeds the proposed unconditional abundance cap, and three tested omission estimates remain above the relevant limiting threshold. The finite-exponent lower bound is T · 2^a/(2^a+1), not T itself. This computation supplies an obstruction, not a unitary-perfect example or a Lean theorem about H3.

This README supersedes the earlier structural-only `CHECKPOINT.md`. `FINAL-MANIFEST.json` describes the overlay; untouched files from the base commit remain part of the checkpoint.
