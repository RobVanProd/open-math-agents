# Independent audit of the prospective next607 lemma

All arithmetic checks passed on 2026-11-29. This is a standard-library Python
audit, not a Lean kernel check. No existing submission, Lean source, compiler,
or remote state was changed.

## Exact scope

The proposed theorem assumes the genuine odd-prime support condition `hP`,
the product identity `E`, `24 <= a`, `32 <= e`,
`{3,5,7,19,31,223,607,3967} ⊆ P`, and `4111 ∉ P`.
Its conclusion is `7933 ∈ P ∨ 8191 ∈ P`. The contradiction calculation below
therefore additionally assumes both of those primes absent. It is not a proof
that the whole 607 branch is impossible.

The core product is exactly `1073741824/536977087`. Multiplying it by
`5057/5056` exceeds 2 by `1566/42421189873`. Thus the existing `low_from_core`
lemma applies at cutoff 5056: every member of P outside the core exceeds 5056.
In particular 127, 1213, and 1783 are absent. This uses genuine `E`; a bare
set containing the core would not justify the exclusion.

## Successor tables and guard assumptions

Each table writes `p+1=c*t`, uses p prime, and excludes `c^2 | p+1` using the
existing `facts257` consequence of E. For odd c >= 223, primality forces t
even; the possible exceptional prime p=2 cannot equal c*t-1.

| c | Quotient bound K | Guards | Prime exceptions below c*K-1 | Far bound |
|---|---:|---|---|---:|
| 223 | 897 | All 83 odd primes <449 except 223,257 |1783 |200030 |
| 3967 |32 |3,5,7,11,13 |7933 |126943 |
|607 |64 |3,5,7,11,13,17,19,23,29,31 |1213,19423 |38847 |
|19423 |8 |3 |none |155383 |
|16447 |13 |3,5,7,11 |none |213810 |

For c = 223, guards below 223 are ruled out by minimum-child status. Every other
guard is at most 443, differs from 257, and is not in the forced core; closure
plus the cutoff5056 excludes it. Thus the guards are justified even though
some exceed c. For all other rows, every guard is below c and follows directly
from minimum-child status. The natural-subtraction t = 0 boundary is nonprime
and satisfies no table exception.

The 223 table's only prime exception 1783 is excluded by the cutoff. Its far
bound 200030 implies the requested 200001. The 3967 exception 7933 is excluded by
the contrary assumption. The old 607 exception 1213 is excluded by the same
cutoff, leaving 19423 or p>=38847. The 16447 far bound 213810 safely implies 200001.
Full quotient lists and exact factorizations of surviving composites are in
`results.json`.

## Weights and closing product

With f(p)=(p+1)/p and B(p)=(p+1)/(p-1), the audited chains are
3→5→19→607→19423, 7→223, and 31→3967. The core and divisor uniqueness justify
the forced edges; the last steps use the finite bounds above. All ten special
nontrivial weights satisfy f(p)<=weight(p)<=B(p). The alternative 607 branch
also satisfies f(607)*B(38847)<=weight(607).

The four recorded root weights agree exactly with `weight-data.json`:
3: 131072/77691; 7: 800008/696875; 31: 65536/63471; 16447: 51400514/51396875.
The omitted root weights 127,4111,8191 may equal 1 only because their absence
has been established or assumed. The remaining root 131071 retains B(131071).

The stronger tail decomposition supplied by workflow_audit matches the
recorded rational constant exactly. Independent trial division confirms all
small exceptions before its four cutoffs:

- Mersenne exponent < 31: 3,7,31,127,8191,131071,524287.
- Single 257 exponent < 22: 4111,16447,263167,16842751.
- Squared 257 exponent < 15: 528391,2113567.
- Cubed 257 exponent < 7: none.

Every omitted candidate has a saved proper divisor, except 0 and 1 which are
directly nonprime. This verifies the finite exceptions, not the new infinite
tail partition proof, which remains workflow_audit's Lean task.

Using the new tail, the exact total equals the recorded rational bound and is
approximately 1.999989512346884, with positive gap approximately 0.0000104876531159.
The old `close257_tight` tail would instead give 2.000018115152307. Consequently
the stronger tail theorem is essential; the old closing theorem alone cannot
establish this proposed contradiction.

## Reproduce

Run `python round9/next607/audit/verify_arithmetic.py` from the workspace root.
The script uses trial division and exact `fractions.Fraction` arithmetic, makes
no network or Lean calls, and writes `results.json`. That JSON records the
SHA-256 of the audited `weight-data.json`.
