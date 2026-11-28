# OEIS A331491: verified determinant formula

**Status, 28 November 2026:** the complete theorem below has a Lean proof, checked with no warnings and only Lean's standard three logical axioms. The source-faithful statement is proposed in [upstream PR #36359](https://github.com/lefttosolve2/open-math-agents/pull/36359), which is pending human review. A proof submission against that statement can follow after it merges. The standalone certificate already proves the full result independently of the proposed statement's placeholder.

The exact-target [Submission.lean](Submission.lean) is also ready. It imports the proposed statement, reuses its matrix definition, and proves `OMA.solution : type_of% @OMA.S_oeis_a331491.main`. The unchanged official checker accepted it against the byte-identical pending statement, including the appended root-qualified target guard and the axiom audit. [The verdict](submission-verdict.json) and [readiness record](submission-readiness.json) are included. This local acceptance is conditional on human acceptance of that exact source translation; the file has not yet been submitted as an upstream proof PR. Its SHA-256 is `48e4e1dbbeca2e0836a62a9b81f1d8a278e88c467dd00884e311564838dec8d3`.

## Exact result

[OEIS A331491](https://oeis.org/A331491), contributed by **Stefano Spezia on 18 January 2020**, lists permanents and separately conjectures this determinant formula. The certificate proves the determinant formula.

For each dimension \(d\), let \(M_d\) be the integer matrix with indices \(0\le i,j<d\) and entries

\[
M_d(i,j)=
\begin{cases}
\left\lfloor\dfrac{j-i+1}{2}\right\rfloor,&i<j,\\
-\left\lfloor\dfrac{i-j+1}{2}\right\rfloor,&i\ge j.
\end{cases}
\]

Its diagonal is zero, its first row is \(0,1,1,2,2,3,3,\ldots\), and it is skew-symmetric and Toeplitz. The theorem is

\[
\det M_0=1,
\qquad
\det M_{2n}=n^2\quad\text{for every integer }n>0.
\]

The zero-dimensional convention and the \(n=1\) case are included. The Lean declaration is `OMA.S_oeis_a331491.certificate` in [Certificate.lean](Certificate.lean), with the exact type

```lean
(toeplitz 0).det = 1 ∧
  ∀ n : ℕ, 0 < n → (toeplitz (2 * n)).det = (n : ℤ) ^ 2
```

## Proof outline

Write \(n=m+1\). Apply the same permutation to rows and columns, putting the original indices in the order
\(0,1,2,4,\ldots,2m,3,5,\ldots,2m+1\). This preserves the determinant and exposes the integer pivot

\[
P=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
\qquad
P^{-1}=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
\qquad \det P=1.
\]

The Schur complement of this pivot is

\[
Q=\begin{pmatrix}L&C\\-C^{\mathsf T}&0\end{pmatrix},
\qquad
L_{ij}=j-i,
\qquad
C_{ij}=j+1+\mathbf 1_{i\le j},
\quad 0\le i,j<m.
\]

Multiplication by \(J=\begin{pmatrix}0&-I\\I&0\end{pmatrix}\) makes \(QJ\) block upper triangular, with diagonal blocks \(C\) and \(C^{\mathsf T}\). A factorization of \(J\) into three unit block-triangular matrices proves \(\det J=1\). Thus \(\det Q=(\det C)^2\), without requiring \(C\) to be invertible.

Finally, subtract each following row of \(C\) from its preceding row, leaving the last row unchanged. This operation has determinant one. For \(m>0\), the resulting matrix is lower triangular with diagonal \(1,\ldots,1,m+1\). For \(m=0\), its determinant is the empty determinant, one. Therefore \(\det C=m+1=n\), giving the claimed square.

All reindexing, integer division, matrix identities, determinant operations, and boundary cases are proved in Lean. Numerical examples are not used as a substitute for the general proof.

## Verification and reproduction

- Lean: **4.33.1** (`leanprover/lean4:v4.33.1`).
- Mathlib: **`0df444a360eaa60ab8c11dca51a86af692955474`**.
- Checked in the Formal Conjectures checkout at **`9097e2f90e66d2f6244209cb1c07f7120d17ec53`**; the certificate imports only `Mathlib`.
- Exit code: **0**. Warnings: **none**.
- Certificate SHA-256: **`5de886b5488ff386e0213cd2a8523882c782582199a90931228faa80e5adfc9a`**.
- Saved output: [verification.log](verification.log).

The exact successful command, run from `/workspace/scratch/309835e6ff83/event142_formal_env`, was:

```sh
ELAN_HOME=/workspace/scratch/309835e6ff83/lean-home LEAN_NUM_THREADS=2 /workspace/scratch/309835e6ff83/lean-home/bin/lake env lean /workspace/scratch/309835e6ff83/round4/A331491Certificate.lean
```

The final audit output was:

```text
'OMA.S_oeis_a331491.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To reproduce elsewhere, use the pinned toolchain and Mathlib revision and run `lake env lean Certificate.lean`. The proof uses no `sorry`, additional axiom, native evaluation oracle, or imported conjecture.

## Source and attribution

The authoritative source is [OEIS A331491](https://oeis.org/A331491), revision 10 of 28 June 2026; its source text is licensed **CC BY-SA 4.0** by the OEIS Foundation. The source's displayed 4×4 example and PARI program fix the indexing used here. Formalization: **@RobVanProd, assisted by OpenAI Codex (GPT-6 Astra Pro)**.

Targeted checks of the entry, its available history and references, related preprints, public Lean repositories, the Palomar registry, and current upstream submissions found no earlier proof of this exact determinant claim. This is a bounded search, not a claim of mathematical priority. The related 2026 result for the symmetric matrix in A083392 concerns a different matrix.
