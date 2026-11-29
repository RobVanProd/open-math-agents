# Full-core extension: these three omission bounds do not close H3

The twelve required primes consume all seven factors of three in the residual successor product. The unconditional full-core estimate uses that core, the existing forbidden primes, ordinary-factor closure, uniqueness and squarefreeness, with no extra omitted prime. Each omission estimate adds exactly its stated absent-prime hypothesis. None of these upper-bound computations assumes the exact unitary balance; that balance supplies the comparison needed for H3.

## Exact scope and comparison

The canonical sibling H3 asks for a uniform upper bound on `a = padicValNat 2 n`, under unitary perfection, the stated unique repeated odd prime condition, `n.factorization 3 = 11`, the listed congruence exclusions, `5 ∣ n`, `1000^6 < a`, `128 ∣ a`, and divisibility by all twelve core primes. It does not assert that the generic residual set alone is unitary perfect.

Write `C = 6561/4096`, let `Q` be the prime support after removing the six fixed primes, and delete the binary-source prime `s` to form `R = Q.erase s`. The exact balance in the canonical source gives

`abundance(Q) = C * 2^a/(2^a+1)`,

`abundance(R) = C * 2^a/(2^a+1) * s/(s+1)`.

Because `s ≥ 11777`, its restoration factor satisfies `(s+1)/s ≤ F := 11778/11777`. Consequently the **finite-exponent residual lower bound** is

`abundance(R) ≥ T * 2^a/(2^a+1)`, where `T := C/F = 25756299/16080896 ≈ 1.6016706407404164`.

The constant `T` is the limiting comparison threshold, not itself a finite-exponent lower bound. If a uniform residual upper bound `U < T` were proved, then `(T-U)*2^a ≤ U`, giving a finite upper bound on `a` as H3 requires. Equivalently, one can restore the source and compare `F*U < C`. Multiplying an upper bound by `F` gives an upper bound for `abundance(Q)`; multiplying the exact value for `Q` by `1/F` gives a lower bound for `abundance(R)`. These directions must not be interchanged.

All twelve core primes avoid the six fixed primes and are below 11777, so they survive both removals. Their successor valuations are `1,1,1,1,1,2` at `5,11,23,29,47,71` respectively, and zero at the other core primes, totaling seven. The residual divisibility bound permits at most seven, so the core uses the entire residual budget.

Canonical source: [the merged R3 reduction](https://github.com/lefttosolve2/open-math-agents/blob/963256b47d13e791918487f21d0652aef5703c4b/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R3.lean), especially `H3`, `remove_source`, and the exact `reduced_balance` in `main`. Its local source SHA-256 is `a1c5e0c9695e99e35688b10121df454c084626530b58b36b87e01ecb6ca1933d`.

## Unconditional obstruction

Let `R` be the twelve-prime core together with `{463,487,733}`. Every element is prime and avoids the forbidden set. Direct exact integer arithmetic gives `prod(p+1) | 2^43 * 3^7 * prod(p)`, with exact ternary valuation seven. Yet its abundance is

`19237055439568896 / 12005227568661053 ≈ 1.6023899030274202`,

which is strictly above `6561/4096 ≈ 1.601806640625`. Thus the generic core constraints alone cannot prove the desired unconditional abundance cap. This finite support is not claimed to come from a unitary-perfect integer. The exact binary-source balance imposes more conditions.

`verify_counterexample.py` independently checks all primalities, the complete integer divisibility, and the strict rational comparison; `counterexample.json` records its operands and quotient.

## Requested three-omission test

The following exact rational path bounds use finite cut 100000 and unweighted potential `rho=1`. The restored upper estimate multiplies the residual upper estimate by `F = 11778/11777`. Every residual estimate exceeds `T`; equivalently, every restored estimate exceeds `C`. Thus none supplies the strict gap needed to bound `a` by this route.

| Omitted prime | Residual upper estimate | Restored upper estimate | Closes branch? |
|---|---:|---:|---|
| 463 | 1.602800637174812 | 1.602936733008826 | No |
| 487 | 1.603332092391528 | 1.603468233352077 | No |
| 733 | 1.603750266837824 | 1.603886443306095 | No |

Exact residual bounds:

- Omit 463: `955702230227807738250242349571816134735685532252736513158047289966415839232/596270183615838153688353546040276050107762982163330889306962490081787109375`.
- Omit 487: `43349701500024268571915302157369464879554767045381227014389520622682112/27037256788993673510112892889079418592116599761997349560260772705078125`.
- Omit 733: `693595224000388297150644834517911438072876272726099632230232329962913792/432483310115344109087711419915419956817200276361196301877498626708984375`.

The full-core upper estimate at this same cut is `43349701500024268571915302157369464879554767045381227014389520622682112/26995679665719767688094394175083269040876079585519619286060333251953125`, approximately 1.605801448113622. Its restored value is approximately 1.605937798750297. These are exact rational numerical estimates under the established path method, not newly checked Lean certificates. No larger finite cut was attempted after the exact obstruction and the failed requested split were established.

## Active paths in the full-core estimate

The main extensions selected by the potential are `5 → 29 → 463 → 59263`, `11 → 43 → 5503`, `23 → 367 → 733`, `31 → 61 → 487 → 15583`, `47 → 751 → 6007`, `71 → 283`, `127 → 71881`, and the optional Mersenne root `8191 → 16381`. The exact finite table and tail thresholds are retained in `fullcore_initial.json`.

## Handoff

The requested three-way omission argument does not follow from these bounds. An upper estimate above `T` does not prove that the corresponding omitted-prime case occurs, or that no sharper estimate could exclude it. The explicit finite counterexample only obstructs an unconditional abundance cap from the generic full-core constraints; it does not refute H3 or satisfy the exact unitary balance. A successful proof would need an additional structural restriction from that balance, a sharper joint argument, or a different case split. No H3 proof, lease, publication, or Lean compilation was attempted here. Expansion stopped after the requested tests.
