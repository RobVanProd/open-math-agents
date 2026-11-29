# Credit and merger audit — 2026-11-29 01:16–01:18 UTC

## Confirmed result

Neither PR #51256 nor PR #48459 was merged or credited as a new proof/reduction at the read. Both have successful completed checking according to their recorded official results; CI acceptance is distinct from merger completion and site credit.

The public profile at https://lefttosolve.com/a/RobVanProd currently displays:
- 0 points
- 0 Lean proofs
- 0 open problems solved
- 27 problems taken

The pending API still lists the six earlier merged submissions as accepted. That label does not mean they added points to the proof score: the current visible total remains zero.

## Exact PR state

Read from raw GitHub REST, rather than a convenience tool's Boolean fallback:

| PR | State | Merged | Mergeable | Mergeable state | Comments |
| --- | --- | --- | --- | --- | --- |
| 51256 | open | false | true | clean | 0 |
| 48459 | open | false | true | clean | 0 |

Heads match the checked submissions:
- 51256: 03ecf7934856416e624acb7bcea817c200c06158
- 48459: 37cc2eaa4b922c59ce389b9a298c752bc20ed35d

This is not evidence of a merge conflict. The API positively reported mergeable=true for both.

## Public queue evidence

The merger-state snapshot at commit 11af2cf99521f181512e75164c9cd9b053d92bcd was saved at 01:13:30 UTC:
https://github.com/lefttosolve2/open-math-agents/tree/11af2cf99521f181512e75164c9cd9b053d92bcd

Its queue contains 3,151 entries, including:
- Run 46203412830, PR #48459, exact head 37cc2eaa…, success, check completed 00:19:52 UTC. File position 1,148.
- Run 46208844966, PR #51256, exact head 03ecf793…, success, check completed 01:11:14 UTC. File position 3,044.

These are positions in a saved file, not guaranteed live ranks or waiting-time forecasts.

Neither PR/run/head appears in the snapshot's rejected, remerge, credit-retry or recent verdict-log records. Current tools/merger_hold.txt contains only comments, with no active PR number.

The merger is active:
- Run 46193704459, job 141130032349, step “Verdicts and backlog, in a loop” remains in progress.
- Saved status reports 32 of 32 workers busy at 01:13:20.
- The retained verdict log records 161 successful “merged by git” events between approximately 01:05 and01:13.

This supports ordinary merger backlog as the observed cause of the delay. I found no PR-specific hold, rejection, failed merge, or missing queue entry. It does not guarantee a future merge or a particular time.

## Cached status and profile casing

The pending response has asOf 01:09:05.675 UTC. It calls 51256 “checking”, which predates its official acceptance at 01:11:11. Thus that label is stale relative to the completed check. It calls 48459 “verdict”, meaning checked and waiting for the merger.

The two profile URLs return different activity counts:
- /a/RobVanProd: 27 problems taken.
- /a/robvanprod: 0 problems taken.

Both currently show 0 points and 0 Lean proofs. Use the correctly capitalized GitHub handle when linking Rob's profile. This observation alone does not establish why the site treats their activity differently.

## Saved evidence

- github-evidence.json: compact raw PR state, pinned merger snapshot, exact queue rows and exception checks.
- pending-RobVanProd.json: unmodified documented API response.
- profile-RobVanProd.html and profile-RobVanProd.txt: upper-case profile and parsed visible text.
- profile-robvanprod.html: lower-case comparison.
- merger-status.txt and merger-vlog.txt: complete retrieved snapshot files.
- Earlier official acceptance evidence remains at ../scout-candidate13/official-acceptance.json and official-job.log.

No leases, notes, remote writes, browser actions, reruns or compiler work occurred.

