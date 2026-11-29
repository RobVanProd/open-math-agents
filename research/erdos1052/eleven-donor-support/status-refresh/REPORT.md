# E11 competing proof and profile status refresh

Observed around **2026-11-29 04:52 UTC**. This was read-only: no compiler, lease, desk note, comment, or PR action.

## Exact competing proof PRs

| PR | State | Exact current head | CI observation |
|---|---|---|---|
| [60744](https://github.com/lefttosolve2/open-math-agents/pull/60744) | Open, unmerged | `df90e846fa6c3635c96835f67d0d1c263166e173` | `check` queued; workflow `46223914570` queued |
| [61436](https://github.com/lefttosolve2/open-math-agents/pull/61436) | Open, unmerged | `a578f738fd51939af0e39922f95b88835be2944d` | No head check runs; workflow `46224723085` completed with conclusion `action_required` |

Both PR titles exactly equal our H1 target. Neither has merged. `action_required` is a workflow state, not a mathematical proof verdict; this refresh did not infer a proof error from it.

## Target and parent

Fresh Left to Solve API responses report `solved: false` and `solution: null` for both:

- Target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R3.H1`
- Parent: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3`

Their exact proof-file paths also return GitHub 404 at freshly observed official main `cf347c82a7bed06685ae09c255f2909029883943`. The 404s concern those specific files, not repository access; main and both PRs were read successfully.

## RobVanProd profile

The [profile](https://lefttosolve.com/a/RobVanProd) currently displays:

| Counter | Value |
|---|---:|
| Points | 2 |
| Lean proofs | 2 |
| Reduction steps | 2 |
| Open problems solved | 0 |
| Problems taken | 34 |

These counters are unchanged from the earlier 03:52 snapshot. The PR54167 submission row now says **Merged — Accepted: merged and credited**, where the earlier snapshot still said Checked. The rows for PR51256 and PR48459 also say Merged.

The saved full HTML, visible text, raw GitHub responses, HTTP receipts, exact proof-file checks, and `SUMMARY.json` preserve the evidence. No new proof acceptance or extra profile point is claimed by this status refresh.
