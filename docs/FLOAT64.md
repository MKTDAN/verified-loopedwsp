# Float64 proof: plan and status

Goal: prove that the published maze network, **run in binary64 floating point the way the upstream runner runs
it**, gives the same answer as the exact-arithmetic theorems (`published_net_solves_maze`,
`published_net_unreachable`). Today those theorems cover exact real arithmetic only.

## Why float64 works: the mechanism

The float64 run lands on exact integers after every loop. It does not carry a small error forward. The checks in
`python/float_mechanism_check.py` confirm each step on every loop of sampled mazes:

1. **Softmax is exactly one-hot at the winner.** The winning key's score exceeds every other by about 100, so
   after max-subtraction its `exp` is `exp(0) = 1` and every other `exp` is below `e^-98`. In binary64,
   `1 + (anything below 2^-54)` rounds to `1`, so the denominator is exactly `1.0` and the winner's weight is
   exactly `1.0`. The other weights are not zero; they are tiny (about `e^-100`).
2. **Leakage survives only as tiny values.** The weighted sum of values is `1 · v_winner` plus tiny terms. When
   the copied bit is `1`, the tiny terms are absorbed and the result is exactly `1`. When it is `0`, the result
   is a tiny number (below `2^-100`), not exactly `0`.
3. **The MLP's half-integer biases absorb the tiny values.** Every neuron that reads a scratch slot also has a
   bias in `{-3.5, ..., -0.5}`. Its pre-activation is an exact half-integer plus tiny terms, which rounds to the
   exact half-integer. So the MLP's branch decisions and outputs are exact.
4. **Clean-up neurons erase the tiny values exactly.** Each scratch slot is read by a pair of bias-0 neurons with
   weights `+1` and `-1`, which write `-x` back. In floating point `x + (-x) = 0` exactly, so every scratch slot
   returns to exactly `0`.

The one lemma behind 1–3 is proved in `lean/VerifiedLoopedWSP/FloatCore.lean`:

> **`fsum_exact_or_tiny`**: a floating-point sum, in **any** order and association, of exact half-integers and
> tiny values equals the exact total when that total is nonzero, and stays tiny when it is zero.

`fsum_eq_one` is the softmax-denominator instance.

## Assumptions the proof will state

These are explicit hypotheses in the theorems, not Lean axioms.

| Assumption | Where it is used | Why it is reasonable |
|---|---|---|
| `RoundModel`: binary64 round-to-nearest fixes half-integers up to `2^41`, absorbs addends below `2^-60` into nonzero half-integers, has error at most `2^-53 \|x\| + 2^-1021`, and is idempotent | everywhere | standard IEEE 754 facts; the absolute term also covers flush-to-zero |
| Any summation order and association, including BLAS blocking | dot products, softmax sums, sparse `reduceat` | `FSum` allows every binary tree and permutation |
| `exp(0) = 1` exactly, and `0 ≤ exp(x) ≤ 2^-130` for `x ≤ -98` | softmax | holds for any reasonable libm (true value below `2^-141`) |
| Score error below `1/2` | which key wins | bounded by `1e-7` in `python/score_roundoff.py` (rational arithmetic, Python) |

Not yet covered: fused multiply-add inside dot products. With FMA, a product and an addition round once
instead of twice; the absorption argument is the same, but `FSum` would need an FMA constructor.

## Steps

| # | Step | Status |
|---|---|---|
| 1 | Rounding model, any-order sums, absorption lemma, softmax denominator | ✅ `FloatCore.lean` (`fsum_exact_or_tiny`, `fsum_eq_one`) |
| 2 | Weight-structure facts in Lean (biases, ±1 weights, clean-up pairs, one `Wo` entry per slot) | checked in Python (`float_mechanism_check.py`); Lean `decide` proofs to do |
| 3 | `exp` model and the softmax row: max is the winner, winner weight exactly `1`, others tiny | to do |
| 4 | Attention output: each scratch slot is the copied bit exactly, or tiny when the bit is `0` | to do (instance of step 1) |
| 5 | Output projection and residual add: slots copied exactly, other coordinates unchanged | to do |
| 6 | MLP: half-bias pre-activations exact (bias as one more leaf), ReLU exact, outputs exact, clean-up gives `0` | to do (instance of step 1) |
| 7 | Induction: the float run equals the ideal integer run at every loop; readout picks the same token | to do (mirrors `real_run_eq_ideal`) |
| 8 | Score error bound in Lean instead of Python | optional; can stay a stated hypothesis |
| 9 | Derive `RoundModel` from a concrete binary64 definition | optional; strengthens the trust base |

Steps 1–7 give a theorem of the form: *for every rounding function satisfying `RoundModel`, every `exp`
satisfying the stated bounds, and every summation order, the float64 run of the published network outputs the
same tokens as the exact run.* That covers the upstream NumPy runner on standard hardware.

## Evidence so far

- `python/float_mechanism_check.py`: every fact above holds on every loop (1,698 loops over 9 mazes, including a
  disconnected one).
- `python/check_exactness.py`: float64 runs at sizes 7–15 stay exactly integral and solve every maze.
- `python/upstream_crosscheck.py`: the upstream runner and the NumPy model agree bit for bit.
