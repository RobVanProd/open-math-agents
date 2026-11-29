# A further support restriction for the 3967-only 607 branch

This package proves a conditional support theorem in the Erdős 1052 reduction tree. It does not prove the remaining uniform exponent bound, eliminate the entire 607 family, or solve Erdős 1052. The earlier submitted support refinement remains unchanged.

## Exact result

Let `P` be a finite set of primes other than 2. Let `m,e : ℕ` satisfy `24 ≤ m`, `32 ≤ e`, and the exact product balance

\[
(2^m+1)(1+257^e)\prod_{p\in P}(p+1)
=2^{m+1}257^e\prod_{p\in P}p.
\]

Assume

\[
\{3,5,7,19,31,223,607\}\subseteq P,
\qquad3967\in P,\qquad4111\notin P.
\]

Then **exactly one of 7933 and 8191 belongs to `P`**. The main declaration is

```lean
OMA.Rob257Next607.exactly_one_7933_8191
```

Its conclusion is expressed explicitly as

```lean
(7933 ∈ P ∨ 8191 ∈ P) ∧ ¬ (7933 ∈ P ∧ 8191 ∈ P)
```

The declarations `force_7933_or_8191` and `not_both_7933_and_8191` give the two parts separately. The second part needs neither exponent lower bound nor the exclusion of 4111. All statements use the actual product balance; no finite search cutoff replaces an unbounded support hypothesis.

## Proof

The expanded forced core has abundance

\[
\prod_{p\in\{3,5,7,19,31,223,607,3967\}}(1+1/p)
=\frac{1073741824}{536977087}.
\]

Adding any other simple prime at most 5056 would make this product exceed 2. The exact balance therefore excludes every such prime outside the core.

For the remaining support, the proof uses the ancestor's established chain-product theorem. A weight `β(p)` lies between `(p+1)/p` and `(p+1)/(p−1)`. When `c` is the smallest eligible odd prime divisor of `p+1`, the required comparison transfers the contribution of `p` to `c`. The balance also makes the already-used suppliers unique: 5 supplies 3, 19 supplies 5, 223 supplies 7, 607 supplies 19, and 3967 supplies 31.

Finite cofactor certificates give the additional chain bounds below. Each line includes the minimum-child hypothesis; these are not unconditional claims about all prime divisors.

| Minimum child | Consequence for its supplying prime `p` |
|---|---|
| 223 | `200001 ≤ p` |
| 3967, with 7933 absent | `126943 ≤ p` |
| 607 | `p = 19423` or `38847 ≤ p` |
| 19423 | `155383 ≤ p` |
| 16447 | `200001 ≤ p` |

The finite certificates classify possible cofactors using divisibility, then check primality only for the short surviving list. Their proofs run in Lean's kernel; they do not use an external primality oracle or `native_decide`.

The infinite remainder is essential. The older tail estimate would give an upper bound above 2 and would not close this argument. The new estimate retains arbitrary weights at the eight roots

\[
3,7,31,127,8191,131071,4111,16447
\]

and separates the five further roots

\[
263167,524287,528391,2113567,16842751.
\]

Writing `B(p)=(p+1)/(p−1)`, the remaining constant is the product of `B` at those five roots and

\[
\frac{2^{31}}{2^{31}-4}
\frac{538968064}{538968062}
\frac{2^{14}257^2}{2^{14}257^2-2}
\frac{2^6 257^3}{2^6 257^3-2}
\frac{257^4}{257^4-3}.
\]

The factor `538968064/538968062` bounds only the class with one factor of 257. The proof separately covers higher powers of 257 and the Mersenne class, so it leaves no unbounded tail untreated.

If both 7933 and 8191 were absent, the resulting exact rational upper bound would be approximately **1.999989512346884**, strictly below the balance value 2. Conversely, including both gives a core lower bound strictly above 2. Together these comparisons prove the result. The decimal is explanatory; Lean checks the exact fractions.

## Verification and reproduction

The complete actual-ancestor check passed with **exit 0**, warnings treated as errors, and **no diagnostics**. It took 98.638 seconds with one compiler thread and used 5,211,360 KiB maximum resident memory. All eleven printed axiom reports, including the final exactly-one theorem, contain only `propext`, `Classical.choice`, and `Quot.sound`. The complete command and reports are saved in `complete-check-verification.json`.

Frozen SHA-256 values:

- Complete proof: `a41b2ae08147167be975c23068d4cf9a19becc1fa5a73667169da3caca996de9`.
- Checked file: `a4548fc7cdeafc4e2516a6da2db66cd0a1e1bf132a592f9bb6cc56530bc37a72`.

Pinned environment:

- Lean: `leanprover/lean4:v4.33.1`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Open Math Agents source: `016ec7d83e94f732d4ed89c524fc926fddf138cf`.

From the prepared project root, with its canonical ancestor module built:

```sh
LEAN_NUM_THREADS=1 lake env lean --threads=1 --memory=7168 \
  -DwarningAsError=true /absolute/path/to/Next607SupportCheck.lean
```

`Next607Support.lean` contains the complete proof. The check variant adds only `#print axioms` commands. `assembly-provenance.json` records this relationship and all component hashes. Four later ancestor comparison lemmas are copied with their full unchanged proofs into fresh namespaces; the source never substitutes assumptions for imported theorems or shadows canonical declarations.

## Files and attribution

- `Next607Support.lean`: complete assembled proof, suitable for review and later integration.
- `DependenciesNext.lean`, `FiniteNext607.lean`, `TailsNext.lean`, `CloseNext.lean`, `WeightsNext.lean`: source components.
- `complete-check.log` and `complete-check-verification.json`: final verification record.
- `weight-data.json` and `audit/`: independently reproduced exact arithmetic and finite-table checks, supplementary to the Lean proof.
- `assemble_check.py`, `make_finite.py`, `make_weights.py`: reproducible assembly and certificate generators.

The chain-product and geometric tail machinery comes from the [canonical ancestor](https://github.com/lefttosolve2/open-math-agents/blob/016ec7d83e94f732d4ed89c524fc926fddf138cf/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean), including contributions by `@adammcarter`. The rational comparison helpers and exceptional-root separation follow later merged reductions, including work by `@aroth01`. The checked observation in `@wtho704`'s team note 231700 motivated the sharper one-257 tail; this package proves the needed complete tail independently from the imported geometric estimates. Detailed source hashes accompany the copied declarations.

This is a checked support refinement within an existing method. It makes no priority claim. No new upstream reduction or proof submission has been made for this package; the earlier accepted reduction and its prepared proof are separate work.
