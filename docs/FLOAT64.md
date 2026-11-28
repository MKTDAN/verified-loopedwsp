# Float64 proof: what is proved, and what is assumed

**Proved** (`lean/VerifiedLoopedWSP/FloatRun.lean`):

- `float_net_solves_maze`: every float64 run of the published maze network on an `n × n` maze with `n ≤ 128`, one
  start, one goal and a reachable start outputs, in every cell, the expected token with a strict margin: `o`
  exactly on a shortest path.
- `float_net_unreachable`: if the start cannot be reached, every float64 run outputs the input maze unchanged.
- `float_run_eq_ideal`: the float64 run equals the exact integer run after every loop.

"Every float64 run" means: the embedding sum, `2n²` loops of attention and MLP, and the readout, as the upstream
runner computes them, with every product and sum rounded and every sum (dot products, sparse matrix columns,
softmax rows) in **any** order and association.

Both theorems use only Lean's standard axioms, plus three explicit hypotheses.

## Assumptions

| Assumption | Statement | Why it is reasonable |
|---|---|---|
| `RoundModel` | binary64 round-to-nearest fixes half-integers up to `2^41`; absorbs addends below `2^-60` into nonzero half-integers; has error at most `2^-53 \|x\| + 2^-1021` for `\|x\| ≤ 2^100`; returns floats unchanged; is symmetric | standard IEEE 754 facts; the absolute term also covers flush-to-zero |
| `ExpModel` | `exp(0) = 1`; `0 ≤ exp(x) ≤ 2^-130` for `x ≤ -98`; `exp` returns floats | any reasonable libm (the true value is below `2^-141`) |
| `ScoreBound` | the runner's attention scores are within `1/2` of the exact scores `100 · score` | bounded by `1e-7` in `python/score_roundoff.py` (rational arithmetic, any summation order, fused multiply-add allowed) |

The scores are the one place where the network is not exact even in principle: the query weights are roundings
of multiples of `100·√8`. Everything downstream of the scores is modelled and proved.

Fused multiply-add elsewhere: in the weighted sum `P V` every product is exact (values are `0` or `1`), so a fused
multiply-add rounds the same way. The sparse products the runner uses (`np.add.reduceat`) do not fuse.

## Why float64 works

The float64 run does not carry a small error forward. `python/float_mechanism_check.py` checks each step on
every loop of sampled mazes:

1. **Softmax is exactly one-hot at the winner.** The winning key leads by about 100, so after max subtraction its
   `exp` is `exp(0) = 1` and every other `exp` is below `2^-130`. In binary64 the denominator is exactly `1.0`
   and the winner's weight is exactly `1.0`; the others are tiny, not zero (`softmaxF_onehot`).
2. **Leakage survives only as tiny values.** The weighted sum is `1 · v_winner` plus tiny terms: exactly `1` when
   the copied bit is `1`, a float below `2^-115` when it is `0` (`attnValF`, `float_attn_step`).
3. **Half-integer biases absorb the tiny values.** Every neuron that reads a scratch slot either has a bias in
   `{-3.5, ..., -0.5}`, so its pre-activation rounds to the exact ideal half-integer (`preF_exact`), or is one of
   the bias-`0` clean-up neurons below.
4. **Clean-up neurons erase them.** Each scratch slot is read by a pair of bias-`0` neurons with weights `±1`
   that write `-x` back; in floating point `x + (-x) = 0` exactly (`outF_scratch`).

All four reduce to one lemma, `fsum_exact_or_tiny` (`FloatCore.lean`): a floating-point sum in any order of exact
half-integers and tiny values equals the exact total when it is nonzero, and stays tiny when it is zero.

## Files

| File | Contents |
|---|---|
| `FloatCore.lean` | `RoundModel`, `FSum` (any-order float sums), `fsum_exact_or_tiny`, `fsum_exact`, `fsum_single` |
| `FloatMLP.lean` | the float MLP (`MlpF`) and `float_mlp_step`: exact next state from a near-integer input |
| `FloatAttn.lean` | sparse products (`FCol`), `ExpModel`, float softmax (`SoftmaxF`), `ScoreBound`, `AttnF`, `float_attn_step` |
| `FloatRun.lean` | one float loop (`BlockF`), float embedding (`EmbF`), `float_run_eq_ideal`, the two end-to-end theorems |

## Consistency of the assumptions

Lean does not prove that some `rnd`, `fexp` and score computation satisfy all three hypotheses at once. If they
could not, the float64 theorems would hold vacuously. The argument that they can is on paper:

- IEEE 754 binary64 round-to-nearest-even, extended to all reals by saturating on overflow, satisfies each field
  of `RoundModel` on its stated range (`exact_half` needs at most 43 significand bits; `absorb` has half-spacing
  at least `2^-55 > 2^-60` around any nonzero half-integer up to `2^41`; `rel` is the standard bound, and the
  `2^-1021` term covers subnormal rounding and flush-to-zero). `rnd : ℝ → ℝ` does not represent infinities or
  NaN, so these are facts about the finite (saturated) extension.
- `fexp := rnd ∘ exp` satisfies `ExpModel`. A real `exp` routine need not be correctly rounded; the only exact
  requirement, `exp(0) = 1`, holds for NumPy's `exp` in our tests but is not established for every code path.
- The exact-score relation satisfies `ScoreBound`, and every `FSum`, `FCol` and `SoftmaxF` has a witness.

An independent check of the upstream runner at side 128 (45 query rows, 4 heads, all 16,384 keys) found a score
error below `2e-9`, well inside `1/2`.

## What remains

| Item | Effect |
|---|---|
| Prove `ScoreBound` in Lean instead of Python | removes Python from the float64 argument |
| Derive `RoundModel` from a concrete definition of binary64 rounding | removes the IEEE facts from the assumptions and shows they are consistent |
| Model a specific `exp` implementation | replaces `ExpModel` with a proof |
| A Lean witness for `RoundModel` (a concrete rounding function) | proves in Lean that the float64 theorems are not vacuous |

The trust base of the exact theorems (the exporter and the forward-pass transcription) applies here too.
