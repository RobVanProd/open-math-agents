# Confirmed profile credit and team audit

One current status pass, 2026-11-29 02:59–03:00 UTC.

## Confirmed profile credit

The live exact-case profile https://lefttosolve.com/a/RobVanProd now displays:

- **1 point**
- **1 Lean proof**
- 0 open problems solved
- 29 problems taken

GitHub confirms that our first-proof PR [#51256](https://github.com/lefttosolve2/open-math-agents/pull/51256) merged at **2026-11-29T02:36:35Z**, authored by RobVanProd. The checked head remains03ecf7934856416e624acb7bcea817c200c06158. The profile feed labels it “Merged—Accepted: merged and credited.” This is actual visible credit, not a pending CI prediction.

Root is checking #54167 separately; I did not query its CI.

## H2 handoff

PR [#53869](https://github.com/lefttosolve2/open-math-agents/pull/53869), which reuses our checked file and declares Uses #247628 and #251295, passed the official checker:

- Run46214407414, job141195086614.
- Accepted at2026-11-29T02:18:18.5559397Z.
- Kernel accepted; axioms limited to propext, Classical.choice, Quot.sound.
- Still open and unmerged at this read.

Earlier competing PR [#52577](https://github.com/lefttosolve2/open-math-agents/pull/52577) also remains open and unmerged. Its head is unchanged from the earlier accepted check. Do not count shared points from #53869 yet.

## 5^4 team response and current port

The board after our independent Python replay DONE #261556 has a new DONE #261637, posted by lead miakichi22 at02:30:44Z.

The lead submitted the complete H1 port as [PR #54852](https://github.com/lefttosolve2/open-math-agents/pull/54852) and released the lease. They explicitly thanked RobVanProd for the replay. They requested a reply only if our counts differed from18,727 /5,546 /7,634 /282 /5,265. Our saved replay matches all of them.

The submitted proof reportedly evaluates the frontier in169 chunks through OMA.FiveFrontier.certifiedFrontier. Its exact one-file PR is open and unmerged, authored by miakichi22, head0e4b6a4db8555fb49c05141e1c0b2b9207da2659. Its official workflow run46216066787 **completed successfully at02:48:22Z**.

**There is no new requested isolated Lean lemma or unfinished port task on this board.** No duplicate implementation is needed. The PR body has no Uses line for our replay; that work was a numerical audit, not a submitted Lean lemma, so no shared-credit claim is made.

## Evidence

- profile-RobVanProd.html and profile-visible-text.txt: retrieved public profile.
- profile-summary.json: visible counters and relevant feed entries.
- five-helper-board-current.json: complete new team note.
- github-evidence.json: current PR metadata and relevant workflow status.

No leases, notes, remote mutations, compiler runs, or repeated polls.

