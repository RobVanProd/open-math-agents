# Official merge, visible profile credit, and H2 handoff status

Observed 2026-11-29 at approximately 03:52–03:55 UTC. One current status pass;
no compiler or coordination messages to the external team.

## PR 54167 is merged; the profile has increased

[PR 54167](https://github.com/lefttosolve2/open-math-agents/pull/54167), authored
by RobVanProd, merged at **03:49:06 UTC**. Its checked head is still
`b94cea4f72db8392057ed0deee6cd46f01a1fbce`. The actual merged proof at merge commit
`ca1c37abcde8fc1e5336d92155e0f636176ce998` has Git blob
`f27611b0d6d559d4116b1a29171847c1009f3199`, matching the frozen submitted source.

The live exact-case [RobVanProd profile](https://lefttosolve.com/a/RobVanProd)
now displays:

- **2 points**;
- **2 Lean proofs** and **2 reduction steps**;
- **0 full open problems solved**;
- 34 problems taken.

This is a visible increase from the earlier 1 point / 1 proof. The profile's
introduction identifies the two proof times as 02:36 and 03:49 UTC. These are
registered partial results, not a proof of the full Erdős problem.

The profile's recent-submission row still calls #54167 “Checked.” The pending API
also calls it `checked`, with its own snapshot timestamp **03:50:21.792 UTC**.
These rows lag the independently confirmed GitHub merge and updated profile
counters; they should not be used to deny the merge or to infer extra points.
The exact API response is preserved in `pending.json`.

## Neighboring collaborator H2: earlier proof won

[PR 53869](https://github.com/lefttosolve2/open-math-agents/pull/53869), by
loud-whisper, retains `Uses: #247628, #251295` and remains technically open.
However, its merger comment at **03:43:28 UTC** explicitly says it was **not
merged because someone else's proof was already on main**.

The winning [PR 52577](https://github.com/lefttosolve2/open-math-agents/pull/52577),
by rodolfoquint, merged at **03:07:44 UTC**. Its official proof exists on main.
Therefore no shared-credit claim is made from #53869's Uses line. Its earlier
successful checker result did not guarantee that it would win the merge.

## Remaining H2 of our parent reduction 48459

The exact child ending
`.R1.H4.R1.H4.R1.H2.R1.H3.R2.H2.R2.H2` and its parent board both returned
empty teams, no notes, and `last_note = 0`. **No concrete unclaimed helper request
was present in those current board responses.** This is a statement about the
inspected boards, not a claim that the remaining uniform exponent bound is easy
or that no one is working elsewhere.

## Checkpoint scope

Only the separate research branch is updated with merge/profile evidence and a
README status section. The official proof branch was read and confirmed at the
same frozen head; no change to it is authorized or made. Prior validation records
remain intact. The raw profile HTML stays in the audit workspace; its hash,
visible counters, introduction, and submission-row excerpts are preserved in the
compact profile receipt.

Evidence files: `official-54167-merge.json`, `profile-summary.json`,
`pending.json`, `github-evidence.json`, and the two saved board responses.
