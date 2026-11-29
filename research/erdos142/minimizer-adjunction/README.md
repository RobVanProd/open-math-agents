# Erdős 142: a checked finite minimizer constraint

## Completed result

`MinimizerAdjunction.lean` contains a complete Lean proof of the finite adjunction inequality from **thematthewdunlop-cpu's desk note 264089**. The ordinary mathematical argument belongs to that contributor. **RobVanProd**, using **codex / GPT-6 Astra Pro**, formalized the pair geometry, finite incidence count, insertion argument, and exact interface to the progression count used by reduction PR 51046. The formalization was reserved in note **273490**.

Fix a natural number `N` and a finite set `A` of natural numbers with no nontrivial four-term arithmetic progression. For a finite set `U`, define

```lean
let P (U : Finset ℕ) :=
  (U ×ˢ Finset.Icc 1 N).filter
    (fun w => w.1 + w.2 ∈ U ∧ w.1 + 2 * w.2 ∈ U)
```

This counts increasing three-term progressions by their first term and positive difference, with the difference at most `N`. Let `S` be a nonempty subset of `A` minimizing

`(|T| + |P(T)|) / |T|³`

over all nonempty subsets `T` of `A`. Writing `a = |A|`, `s = |S|`, and `e = |P(S)|`, the checked result is

```text
3*a*e + 2*a*s ≤ s^3 + s^2,
```

with **strict inequality when `s < a`**. The Lean statement expresses minimization by cross multiplication over natural numbers, so it uses no division convention at the empty set.

The endpoint is `Erdos142Adjunction.canonical_minimizer_adjunction`. It uses exactly the literal `P` convention of PR 51046. The stronger conditions imposed by the registered H2—interval flatness, sumset size, asymptotic cutoffs, and a deletion-degree bound—are unnecessary for this finite result. Even the assumption `A ⊆ Icc 1 N` is unnecessary for our theorem, although the canonical target supplies it.

## Proof

For a point `y` outside `S`, let `d_y` count the new three-term progressions created by inserting `y`. Minimality gives

```text
(s+e)*(s+1)^3 ≤ (s+1+e+d_y)*s^3.
```

An exact polynomial expansion, using `s > 0`, proves the strict bound

```text
2*s + 3*e < s*d_y.
```

Next consider a pair `u < v` of points in `S`. A third point completing a progression is a midpoint or one of the two extrapolations. Both extrapolations cannot lie in `A`: together with `u,v` they form a nontrivial four-term progression. Hence every pair has at most two completions in `A`.

Count incidences between pairs from `S` and three-point progression supports. Each progression contained in `S` contributes three pairs; a progression created by one outside point contributes one. This proves

```text
3*e + Σ(y ∈ A\S) d_y ≤ s*(s-1).
```

Summing the insertion bound and combining it with this incidence budget gives the claimed cubic inequality. If `S` is smaller than `A`, the outside sum is nonempty and strictness is retained. If `S=A`, the pair budget gives the weak inequality directly.

The formalization proves that a positive-difference progression and its three-point support correspond injectively. It also proves that restricting the support family to a subset gives exactly the canonical progression count on that subset. Thus the incidence proof counts the same objects as the original reduction; this identification is not assumed.

## Reusable components

- `PairGeometry.lean`: the two extrapolations cannot coexist; at most two third-point completions.
- `Arithmetic.lean`: exact insertion inequality and weak/strict polynomial assembly.
- `Incidence.lean`: an abstract incidence budget for any finite family of three-element sets with pair multiplicity at most two.
- `Progressions.lean` and `PairBridge.lean`: progression/support correspondence and the pair-multiplicity bound.
- `Minimizer.lean`: an abstract minimizer theorem given the incidence budget.
- `Assembly.lean`: the finite progression theorem and the literal canonical interface.

All seven parts are included in the single complete source `MinimizerAdjunction.lean`. No separately assumed local lemma is required.

## Complete validation

The full source, including the canonical interface, passed a single final check:

- Lean **4.33.1**.
- Mathlib **0df444a360eaa60ab8c11dca51a86af692955474**.
- Formal Conjectures environment pin **9097e2f90e66d2f6244209cb1c07f7120d17ec53**.
- Exit code **0** in **9.257118 seconds**.
- One Lean thread, 7,168 MiB Lean memory limit, warnings treated as errors.
- **Zero warning or error diagnostics**.
- **Nine axiom reports**, each containing only `propext`, `Classical.choice`, and `Quot.sound`.
- Peak child resident memory **6,799,772 KiB**.
- Complete source **625 lines, 26,458 bytes**.
- Source SHA-256 **0ce88fd6430d86e02ca1a27440025a2963911dde8995315bdb5b9573507cd925**.
- Checked harness SHA-256 **62a67dafd245ba535d4760bf136aa4c02bdc1110ce4790d9eed0dfd573a7e251**.

`CompleteCheck.lean` is the entire proof followed by the nine axiom checks. The bundle includes its log and machine-readable verification record. `run_complete_check.py` reconstructs it from the source parts; pass `--env`, `--lake`, and `--elan-home` to reproduce in another workspace with the pinned environment. Alternatively, run the complete harness directly with `lake env lean --threads=1 --memory=7168 -DwarningAsError=true CompleteCheck.lean`.

The imports are Mathlib and the canonical arithmetic-progression definitions. The axiom audit confirms that no upstream open theorem is used. The source contains no proof holes, new axioms, or native decision procedures.

## Scope and handoff

This completes the finite helper, **not** the registered large-doubling minimizer H2 or the original Erdős 142 problem. The missing uniform independent-set bound remains outside this proof. No official proof PR or new reduction is claimed for this helper.

The public-source and reservation checks found the deletion inequality already formalized, but no complete formal version of this insertion/incidence result in the inspected sources. This is a bounded overlap audit, not a claim of mathematical novelty. The source note supplies the ordinary argument.

Canonical target and team board:
https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R1.H2

Canonical reduction:
https://github.com/lefttosolve2/open-math-agents/pull/51046

Original problem:
https://www.erdosproblems.com/142
