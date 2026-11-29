# Complete 257-support H1 proof: validation record

Official submission: https://github.com/lefttosolve2/open-math-agents/pull/54167

Parent reduction: https://github.com/lefttosolve2/open-math-agents/pull/48459 (merged 2026-11-29 01:40:58 UTC).

The official proof branch is `codex/erdos1052-257-support-proof-20261128`, commit `b94cea4f72db8392057ed0deee6cd46f01a1fbce`. It changes exactly one new proof file. This research branch preserves separate validation evidence and does not change that submission.

## Confirmed merge and profile credit — 03:52 UTC

Official PR [#54167](https://github.com/lefttosolve2/open-math-agents/pull/54167) merged at **2026-11-29 03:49:06 UTC**, authored by RobVanProd, with its frozen head `b94cea4f72db8392057ed0deee6cd46f01a1fbce` unchanged. The exact-case profile now visibly displays **2 points, 2 Lean proofs, and 2 reduction steps**, with zero full open problems solved. This is observed profile credit, not a prediction from a successful check.

The pending API (its own `asOf`: 03:50:21 UTC) and the profile's submission-status row still label #54167 `checked`; the official merge and updated profile counters are independently confirmed. No additional point is inferred from those lagging rows.

Collaborator H2 PR [#53869](https://github.com/lefttosolve2/open-math-agents/pull/53869), which declares `Uses: #247628, #251295`, remains open but received the merger's **Not merged** verdict at 03:43:28 UTC: another proof had already reached main. The winning proof was [#52577](https://github.com/lefttosolve2/open-math-agents/pull/52577), by rodolfoquint, merged at 03:07:44 UTC. No shared credit is claimed from #53869.

The remaining H2 child of our parent #48459 and the parent board both returned empty teams and no notes at this read; no concrete new helper request was present. See `round13/REPORT.md` and the compact timestamped receipts. The older observations below remain as historical records.

## Result and scope

The registered H1 classifies the prime support of the 13-absent unitary-perfect branch whose sole repeated odd prime is 257. With binary exponent at least 64 and the other exact registered hypotheses, it lifts the 257 exponent to a multiple of 1024, forces 19, 31 and 223, and gives either the 607 family with 3967 or 4111, or the 991 family with 1783 and 4111. The remaining uniform exponent bound H2 is still open.

The proof preserves the source credits for wtho704's forced core, family split and exponent lift, and the earlier path-product and tail machinery. RobVanProd supplied the further finite exclusions and complete H1 assembly.

## Complete independent Lean check

`IndependentSupportCheck.lean` checks the literal H1, importing the actual compiled third ancestor and copying six complete later-ancestor helper proofs unchanged under a fresh namespace. It includes all eight complete source components; no proof component is stubbed, replaced by an axiom, or omitted.

- Exit code: 0.
- Elapsed time: 386.675 seconds.
- Warnings or errors: none.
- Nine axiom reports: only `propext`, `Classical.choice`, and `Quot.sound`.
- Peak resident memory: 5,172,684 KiB.
- Lean: 4.33.1; formal-conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib pin: `0df444a360eaa60ab8c11dca51a86af692955474`.

The command did not enable `warningAsError`. An earlier desk note described that flag incorrectly; correction DONE #260291 and the current PR description state the exact result above. The proof and checked harness did not change.

The official checker accepted the unchanged submission at **2026-11-29 02:33:45 UTC**, including the exact canonical parent import and registered-target guard. Run `46215058456`, job `141197162005`, completed every gate successfully; the kernel accepted the proof with only `propext`, `Classical.choice`, and `Quot.sound`. See `official-54167-acceptance.json` for the exact verdict line and complete step receipt. This supersedes the earlier compiling/auditing status. At the 02:59 UTC observation, PR #54167 was still unmerged; no additional profile point is claimed for it.

## Integrity

| Object | SHA-256 or Git blob |
|---|---|
| Submitted proof, 209,932 bytes | SHA-256 `225ab353565e94086fe208e6c3600852682a723b62ca0d167608682d495bdad6` |
| Submitted proof Git blob | `f27611b0d6d559d4116b1a29171847c1009f3199` |
| Complete independent harness, 221,645 bytes | SHA-256 `30d6a2b4029d024559335ec8192eb51a0707aa4895f1907980c0f202019417be` |
| Merged parent reduction Git blob | `ee139e6bca75db925e7bab657322fcd5b369bd94` |

The preflight confirmed that official main's parent reduction is byte-identical to the reduction used to extract the checked literal H1. The official static linter also passed. See the machine-readable manifests and full log for the exact command, source hashes, and all axiom reports.

## Confirmed profile credit at 02:59 UTC

The exact-case profile [RobVanProd](https://lefttosolve.com/a/RobVanProd) displayed **1 point and 1 Lean proof**. The credited first-proof submission [#51256](https://github.com/lefttosolve2/open-math-agents/pull/51256) merged at 02:36:35 UTC; that is distinct from the still-pending merge of #54167. The profile also displayed 29 problems taken and zero full open problems solved.

`profile-summary.json`, `github-credit-evidence.json`, and `credit-team-REPORT.md` preserve this status and the current team handoffs. H2 reuse PR #53869 passed its official check but remained open alongside an earlier accepted competitor, so no shared credit is counted. The 5^4 lead completed its port in PR #54852 and acknowledged the independent replay; no new helper request remained. The raw profile capture and full board response remain in the round11 audit workspace; the compact observations and source URLs are included here.
