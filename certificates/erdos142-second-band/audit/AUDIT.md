# Independent audit of the second interval classification

## Verdict and exact source

The proposed classification is correct as stated, and the inspected Lean theorem types express it faithfully. No mathematical, endpoint, target-shadowing, or attribution defect was found.

Audited source: `../SecondBand.lean`, SHA-256
`ff2f66ae8e188b00c6ab575cfd656c9766b9a1af3e4f64b6c608e3cd63a00784`.

This hash matches `verification.json`. The saved `lean-check.log` agrees byte-for-byte with its recorded stdout. The report records exit code 0, no warnings, and only `propext`, `Classical.choice`, and `Quot.sound` for all three main declarations. I reviewed that evidence and the complete source; I did not run a redundant Lean build.

The final theorems use `Set.IsAPOfLengthFree.maxCard`, which is exactly the definition abbreviated by `Erdos142.r` at the pinned Formal Conjectures commit. The source imports AP.Basic directly. It does not import an answer placeholder, refer to the upstream conjecture as a proof, or redefine `Set.IsAPOfLengthFree` or `maxCard`. Its sole `r` abbreviation is the canonical constant within the fresh namespace `Erdos142SecondBand`.

## Exact mathematical claim

For natural numbers `k,N` satisfying `3 ≤ k` and `2*k ≤ N ≤ 3*k-3`, the largest size of a subset of `{1,...,N}` avoiding a nonconstant k-term arithmetic progression is `N-2`. Every set attaining that cardinality, and only such a set, is the complement of two points `x<y` with

```
1 ≤ x < y ≤ N
N - 2*k + 1 ≤ x ≤ k
N - k + 1 ≤ y ≤ 2*k
y - x ≤ k
x % 2 ≠ y % 2.
```

`maximizer_iff` explicitly requires interval containment, AP-freeness, and equality of the cardinality with the canonical maximum. Thus “maximizer” means maximum cardinality, not merely maximal under inclusion. `pair_erase_free_iff` separately supplies the exact two-deletion criterion. `r_second_band` connects that criterion to the extremal cardinality.

## Analytic proof and endpoint audit

### 1. List all possible progression differences

If `a,a+d,...,a+(k-1)d` lies in `[1,N]`, then `a≥1`, `d≥1`, and

`(k-1)d ≤ N-1 ≤ 3k-4 < 3(k-1)`.

Since `k≥3`, the only possible positive differences are 1 and 2. The source's `band_step` proves precisely this implication; there is no omitted progression with difference 3 at the upper endpoint `N=3k-3`.

The canonical set definition also excludes a zero-difference progression of length k: its underlying set would have cardinality one. The credited `apFree_iff` is the correct bridge from the canonical set predicate to positive differences.

### 2. Consecutive progressions give three gap conditions

Deleting `x<y` leaves consecutive runs of lengths `x-1`, `y-x-1`, and `N-y`. They all have length less than k exactly when

`x≤k`, `y≥N-k+1`, and `y-x≤k`.

Necessity can equivalently use the first k-block, the last k-block, and a k-block strictly between the holes when the middle gap is too long. These conditions imply the two additional bounds in the statement:

`x ≥ y-k ≥ N-2k+1`, and `y ≤ x+k ≤ 2k`.

The additional bounds are redundant but correct. The Lean proof obtains them by additional progression arguments instead of this shorter derivation.

### 3. Difference-two progressions give opposite parity

Because `N≥2k`, both `{1,3,...,2k-1}` and `{2,4,...,2k}` lie in the interval. They are disjoint, so a set with exactly two holes must delete one odd and one even point.

Conversely, consider any difference-two progression starting at a. Choose the hole z of the same parity as a. The displayed bounds put both holes in `[N-2k+1,2k]`. The progression's last term bound gives `a≤N-2k+2`. Thus z could be below a by at most one; equal parity excludes that case. Similarly `z≤2k` and `a≥1` put z at most one above `a+2k-2`; equal parity again excludes that case. Therefore

`a ≤ z ≤ a+2(k-1)` and `z≡a (mod 2)`.

Hence `z=a+2i` for some `0≤i<k`: every such progression meets a hole. This proves sufficiency and verifies the one-unit endpoint margins.

### 4. Establish the exact maximum

The two disjoint consecutive k-blocks `[1,k]` and `[k+1,2k]` require distinct omissions. Every AP-free subset therefore has size at most `N-2`.

The following holes satisfy the criterion throughout the stated interval:

- Odd k: `(x,y)=(k,2k)`.
- Even k: `(x,y)=(k-1,2k-2)`.

All holes lie in `[1,N]` and are distinct. The even case automatically has `k≥4`. At the upper endpoint, the even witness attains `y=N-k+1` exactly; no strict inequality was silently used. These constructions give size `N-2`. Any maximizer then has a complement of cardinality two, which can be sorted and passed to the two-deletion criterion.

### 5. Boundary examples

- Smallest admissible case: `k=3,N=6`. The four possible omitted pairs are `{1,4}`, `{2,5}`, `{3,4}`, and `{3,6}`; all maximizers have size 4.
- Upper endpoint for even k: `k=4,N=9`. The two pairs are `{3,6}` and `{4,7}`, giving size 7.
- The lower interval bound matters: `r_3(5)=4`, not `5-2`. At `k=4,N=7`, deleting the same-parity pair `{3,5}` still gives a maximizer, so opposite parity cannot be required below `N=2k`.
- The upper bound cannot simply be extended uniformly: `r_3(7)=4`, not `7-2`, and `r_6(16)=13`, not `16-2`. Difference-three progressions appear at `N=3k-2`.

## Independent finite computation

Run:

```bash
python3 check_band.py --max-k 8
```

`check_band.py` generates every positive-difference k-term progression directly. Its optimizer does not assume that the maximum is `N-2`, restrict candidate sets to two holes, or assume that only differences 1 and 2 occur.

It visited every one of **4,706,112 subsets** in all **21 admissible intervals for k=3,...,8**. A subset was pruned only when smaller than an AP-free set already found; 19,220 remaining candidates were individually tested against the progression list. This pruning preserves both the exact maximum and every set attaining it. The computed maxima and complete lists of maximizers agree with the claimed classification in every case. A separate enumeration of every pair of holes also verified the pair criterion and both uniform witness choices. `results.json` records all cases and the outside-range examples above.

This is diagnostic evidence independent of the Lean argument, not a replacement for the general proof.

## Attribution and prior-work overlap

Normalized proof-body comparisons confirm that all eight reused helper proofs match their credited local source snapshots:

- `apFree_iff`, `exists_maximizer`, and `card_le_r`: mucoucah's R3 reduction at commit `34b452fada8ed7cfc76cde31d4e97527a191e454`.
- `missing_term`, the two cardinality bounds, `deleted_point`, and `pair_erase_card`: our earlier critical-interval certificate.

The comparison results are in `source-audit.json`. The file and README give the relevant credits and immutable source links.

The inspected sturdy4days source at commit `5a28d31d76ec78e8dbaa85dbf16406669dc2e9c7` already gives substantial overlap in the value formula. `exact_below_minFac` covers the entire present interval for odd k, because `k.minFac≥3`. Its `diagonal_band` with h=2 gives `r_k(N)=N-2` whenever `2k≤N≤3k-6`. The inspected file does not give the present description of every maximizer.

The saved board notes from MacChan1203, IDs 129724, 129833, and 129847, classify the preceding singleton interval `k≤N≤2k-2`. Our prior certificate treats `N=2k-1`. I found no matching full classification in the inspected local board snapshots. Those snapshots expose a bounded window of notes, so this is not an exhaustive priority search.

## Scope for publication

The README's scope is accurate: this is a checked finite structural helper using the canonical extremal function. It neither proves the registered asymptotic target nor supplies a new fixed-k asymptotic estimate. Do not present the cardinality formula as new, claim mathematical priority, or use this certificate as a proof of an unrelated leased asymptotic hypothesis. It can be shared with its exact theorem statements, verification record, source credits, and the bounded prior-work audit.
