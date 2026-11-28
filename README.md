# Verified LoopedWSP

Machine-checked proofs, in Lean 4, about the looped transformers that Claude hand-wrote in
[Looped Weight-Space Programming](https://mbzuai-oryx.github.io/LoopedWSP/) (Elsayed et al., MBZUAI, 2026).

The upstream work shows the maze transformer solving mazes far larger than it was checked on, but that evidence
comes from tests. This project replaces "tested up to 100×100" with a proof, in exact real arithmetic and in
float64.

> **Read this first: what "float64" covers.** The float64 theorems hold for **every** float64 run of the published
> network, in any summation order, under three stated assumptions that Lean does not check: standard IEEE 754
> round-to-nearest facts (`RoundModel`), basic accuracy of `exp` (`ExpModel`), and attention scores within `1/2` of
> exact (`ScoreBound`). The last one is bounded by `1e-7` in Python (`python/score_roundoff.py`), not in Lean. See
> [What this does and does not show](#what-this-does-and-does-not-show).

**Main theorem** (`published_net_solves_maze`, `lean/VerifiedLoopedWSP/Final.lean`). Take any `n × n` maze with
`n ≤ 128`, one start, one goal and a reachable start, encoded by the published embedding tables. The published
block runs over the reals, with genuine softmax attention over all `n²` cells, for the `2n²` loops LoopedWSP
uses. Here the query weights are the exact multiples of `100·√8` that the published float64 values round; the
published values themselves are covered by the float64 theorems below. Then every cell's readout strictly prefers the right token: `#` on walls, `S`/`G` on start and goal, `o`
exactly on a shortest path from start to goal, and blank elsewhere. No `sorry`; only Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

**Unreachable start** (`published_net_unreachable`, `lean/VerifiedLoopedWSP/Unreachable.lean`). Same setting, but
the start cannot be reached from the goal. Then every cell's readout strictly prefers its input character: the
output is the input maze, with no `o` anywhere. Together, the two theorems cover every maze written in the
characters `# SG` with one start and one goal.

**Float64** (`float_net_solves_maze`, `float_net_unreachable`, `lean/VerifiedLoopedWSP/FloatRun.lean`). The same
two conclusions for every float64 run of the network as the upstream runner computes it: embedding, `2n²` loops of
attention and MLP, and readout, with every product and sum rounded and every sum in any order. The proof shows the
float64 run equals the exact integer run after every loop (`float_run_eq_ideal`).

## What this does and does not show

**What is proved.** For every square maze with side `n ≤ 128`, one start and one goal, the published weights
give the right answer after the `2n²` loops LoopedWSP uses: exactly a shortest path when the start is reachable,
and the unchanged maze when it is not. This holds with exact real arithmetic and real softmax over all `n²` cells,
and for every float64 run under the assumptions below. Lean checks every step; only its standard axioms are used.

**Limitations, stated plainly:**

1. **Float64 rests on three stated assumptions.** The float64 theorems take these as hypotheses:
   - `RoundModel`: binary64 round-to-nearest fixes half-integers up to `2^41`, absorbs addends below `2^-60` into
     nonzero half-integers, has error at most `2^-53 |x| + 2^-1021` (which also covers flush-to-zero), returns
     floats unchanged, and is symmetric. These are standard IEEE 754 facts, but Lean does not derive them from a
     definition of binary64.
   - `ExpModel`: `exp(0) = 1` exactly, `0 ≤ exp(x) ≤ 2^-130` for `x ≤ -98`, and `exp` returns floats. This
     holds for any reasonable `exp` (the true value is below `2^-141`).
   - `ScoreBound`: the attention scores the runner computes are within `1/2` of the exact scores (`scoreSem` is
     left abstract: Lean does not model how the runner computes the scores). The query weights
     are roundings of multiples of `100·√8`, so the scores are not exact. `python/score_roundoff.py` bounds the
     error by `1e-7` for every pair of cells through side 128, under a binary64 model with any summation order and
     fused multiply-add. That bound is checked by Python, not by Lean.

   Everything else in the float64 run is proved: max subtraction, normalization, the weighted sum, the output
   projection, the MLP, the residual additions, the embedding and the readout, each rounded and each sum in any
   order. Why it works: softmax leakage enters only as values below `2^-115`, half-integer biases absorb them and
   clean-up neurons erase them, so every loop ends on exact integers ([docs/FLOAT64.md](docs/FLOAT64.md);
   `python/float_mechanism_check.py` checks each step numerically).

2. **Why 128.** The limit comes from the published network, not from the proof. Its row and column embedding
   tables have 128 entries, so it cannot represent a wider maze. The looped block itself is proved for up to
   `2^90` cells given its position encoding. A larger maze would need larger tables, that is, a different network.

3. **Input format.** The theorems assume exactly one start and one goal, as the Maze-Hard task does; a maze
   with no start, or two goals, is not a valid input. Both reachable and unreachable starts are covered.
   Mazes are square because the network's input is: the upstream runner pads every row to the number of rows
   with open cells, so a rectangular maze becomes a different, square one.

4. **Trust base.** Lean checks the proof, but two pieces sit outside it:
   - `python/export_lean.py` translates `maze.npz` into `Weights.lean`. The reproduction script checks the
     archive's SHA-256, regenerates the file and compares it byte for byte, and the exporter compares every
     array exactly. The exporter itself is still trusted.
   - The forward pass (embedding sum, residual attention, residual ReLU MLP, readout) is transcribed by hand
     from the pinned upstream
     [`run.py`](https://github.com/mbzuai-oryx/LoopedWSP/blob/2752cd9f2d2e1e3e30e6686b3dbc23d8bcab875c/weights/run.py).
     `python/upstream_crosscheck.py` runs that pinned file (after checking its SHA-256) next to our independent
     NumPy model, which the Lean definitions follow. On 14 mazes, including a disconnected one, the two agree
     bit for bit on the residual stream after every loop, the logits and the decoded output. That is evidence,
     not proof: the match between the Lean definitions and the NumPy model is checked by reading, and remains
     trusted.

5. **One network, one task.** The maze is a known algorithm (breadth-first search) on a toy task. The point is
   the method: an AI-written network, a proof that covers every maze size the network supports, and a checker
   anyone can run. Parts transfer (the graph-level wave proof in Layer A, the softmax lemmas); the per-neuron MLP
   theorems are specific to these weights and would have to be redone for another network.

6. **How it was made.** The Lean formalization was written with substantial help from Claude Opus 5.5, and
   reproduction checks with GPT-6.2 Sol (see [License and credit](#license-and-credit)). The proof's validity does not
   depend on who wrote it: `lake build` checks every step, and anyone can rerun it.

**Related work, briefly.** Huang (2026) proves LLM-written transformers correct in Lean on *fixed finite* input
domains. Spec2Weights certifies LLM-written networks with SMT and induction up to stated bounds, including
float32 execution, without a proof assistant. As far as we know, this is the first machine-checked proof that a
*looped* LLM-written transformer is correct for every input size it supports, tied to an algorithm proved
correct on arbitrary graphs, in exact arithmetic and in float64 under stated assumptions. It is a narrow result:
one network, one task.

## Status

| Layer | Statement | Status |
|---|---|---|
| A | The mod-3 BFS wave is correct on any graph (`wave_iff_reach`, `visited_ok`, `mod3_pointer`, `mod3_closer`) | ✅ **machine-checked** (Lean 4.36.0, core only, no `sorry`, standard axioms only) |
| B | One loop of the published weights refines one wave step | ✅ **MLP and attention machine-checked** (`MlpSpec.lean`, `Wave.lean`, `Attention.lean`, `Softmax.lean`). Pointers proved correct (`Pointer.lean`). Per-loop refinement also holds empirically on 20 mazes (`python/refinement_check.py`). |
| C | Induction over loops, real softmax, readout | ✅ **machine-checked over the reals**: `path_correct`, `grid_path_correct`, `net_step`, `robust_step`, `real_run_eq_ideal`, `published_net_solves_maze`, `published_net_unreachable`. |
| F | The same in float64 | ✅ **machine-checked under `RoundModel`, `ExpModel`, `ScoreBound`**: `fsum_exact_or_tiny`, `float_mlp_step`, `float_attn_step`, `float_run_eq_ideal`, `float_net_solves_maze`, `float_net_unreachable`. |

What Layer B proves today (`lean/VerifiedLoopedWSP/`):
- `Weights.lean` is generated from `maze.npz` by `python/export_lean.py`. The exporter checks that every
  weight is an exact integer (or a half-integer bias) and that the round trip reproduces W1, b1 and W2 exactly.
- `MlpSpec.lean` gives one theorem per output coordinate of the published 86-neuron MLP, in exact integer
  arithmetic. Each theorem covers **every** 0/1 input, not just the reachable states:
  - mod-3 wave bits (`mlp_m0..2`);
  - pointers with D, L, R, U priority (`mlp_ptrD..U`);
  - path tracing (`mlp_path`).
- `mlp_scratch_cleared` (absorption): the MLP erases all 20 scratch coordinates exactly, whatever integer value
  they held.
- `wave_step`: on any graph, the update the MLP computes turns the mod-3 labels after `t` loops into the labels
  after `t + 1` loops. It relies on a new frontier lemma: an unreached cell's reached neighbours were all first
  reached on the latest loop.
- `mlp_is_modStep` connects the two, given that attention delivers each neighbour's bits.
- `headScore_eq` and `attention_gap`: the published query and key weights score each key by minus its squared
  distance to the head's target. The clamped target (the neighbour, or the cell itself on the border) wins by at
  least 100.
- `softmax_winner_ge` and `maze_attention_off_target` (Mathlib, reals): every other key gets softmax weight at
  most e^-100.
- `ptr_correct` and `mlp_is_ptrStep`: once a cell is reached, the published MLP points it at the first neighbour
  (D, L, R, U order) that is exactly one step closer to the goal. This uses only that the grid's neighbour
  relation is symmetric.

What Layer C proves today:
- `path_correct` (`Path.lean`): run the three updates for `T ≥ 2d + 1` loops, where `d` is the loop at which the
  start is first reached. The cells on the path are then exactly the chain from the start that follows the
  pointers. That chain reaches the goal in exactly `d` adjacent steps, each one closer (`chain_first`,
  `chain_end`, `chain_adjacent`, `chain_unique`), so it is a shortest path.
- `first_lt_card` (`Grid2D.lean`): on a finite graph `d < |V|`, so on an `n × n` maze `2d + 1 ≤ 2n²`, the number
  of loops LoopedWSP runs.
- `grid_path_correct`: the concrete `n × n` grid. Each head reads the cell below, left, right or above, or itself
  at the border, matching `attention_gap`. The grid facts the proof needs are proved, not assumed.

Real numbers, end to end:
- `net_step` (`Network.lean`): with exact attention, one loop of the published MLP maps the full 35-coordinate
  state to the next one.
- `attnR_eq` and `attn_close` (`RealNet.lean`, `RealGrid.lean`): with the published W_v and W_o, attention
  writes only the scratch slots. Each slot gets the intended neighbour's value plus at most `(n²-1)e^-100`.
- `robust_step` (`Robust.lean`): the published MLP over the reals removes any scratch-only error up to 1/128
  **exactly**. Its 19 neuron pairs never straddle a ReLU kink, and its 24 clean-up pairs (20 of them on the scratch) erase what they read.
- `real_run_eq_ideal`: by induction, the real run equals the integer run at every loop
  (`real_run_eq_ideal_of_bin` is the same statement for any run whose path bits stay 0/1).
- `published_net_solves_maze` (`Final.lean`): the published embedding tables give the initial state
  (`embed_eq`), and the published readout picks the right token in every cell.
- `path_only_start` and `published_net_unreachable` (`Unreachable.lean`): if the start is never reached, its
  pointers are never set, so no cell ever joins the path and the readout reproduces the input maze.

The float64 evidence (`python/check_exactness.py`) covers sizes 7, 9, 11 and 15, with 3 random mazes
each (seeds 0–2), all solved correctly against the independent BFS reference:
- After every loop the whole residual stream is exactly integral.
- The minimum attention score gap is approximately 100 in each run.
- Softmax rows are not exactly one-hot (the off-target mass is about e^-100), but that error is absorbed by the
  residual stream.

The refinement check uses sizes 7, 9, 11 and 13 with seeds 0–4. The deterministic checks in
`python/boundary_check.py` cover two equally short paths from a corner, disconnected endpoints
(the case `published_net_unreachable` proves), and the position encoding at row and column 127.
At size 128 they also check the four heads' winning keys and score gaps at the four corners and
at (64, 64), against all 16,384 keys. This evaluates attention scores without running the full recurrence.

## Layout

```
lean/      Lean 4 project (Lean v4.36.0, the same pin as TorchLean; core Lean for Layers A/B, Mathlib v4.36.0 for the real-number parts)
python/    Independent NumPy re-implementation, BFS reference, numerical-exactness and float64-mechanism checks
paper/     LaTeX source (main.tex, refs.bib)
scripts/   reproduce.ps1: one command to rebuild every number and proof
docs/      PUBLISHING.md, FLOAT64.md (float64 theorems, assumptions, mechanism)
```

The upstream weights are **not** copied into this repository. `scripts/reproduce.ps1` expects a clone of
`https://github.com/mbzuai-oryx/LoopedWSP` and checks the SHA-256 of both the weight archive and runner
configuration. It regenerates `Weights.lean` and compares it with the checked-in source.

The forward-pass transcription can be reviewed against the pinned upstream
[`run.py`](https://github.com/mbzuai-oryx/LoopedWSP/blob/2752cd9f2d2e1e3e30e6686b3dbc23d8bcab875c/weights/run.py).
For the maze configuration, `forward` sums the three embedding fields and repeats the single block,
then reads logits at every cell. In `layer`, the output projection is added to the residual before
the ReLU MLP, which also has a residual addition. The normalized softmax in the real model equals
the max-shifted formula in exact arithmetic. The exporter and the forward-pass transcription are
part of the trust base. The independent NumPy implementation uses dense matrices and the upstream
runner sparse ones; `python/upstream_crosscheck.py` finds the two bitwise identical on the mazes it
runs, but identical results on every input are not established.

The float64 analysis in `python/score_roundoff.py` bounds the score error by `1e-7`
for every pair of cells through side 128. It reconstructs the stored query coefficients as
exact dyadics and uses rational error arithmetic under a binary64 round-to-nearest model
for the projections, dot product, square root and division. In `RoundingBudget.lean`,
`perturbed_softmax_avg_close` proves that score errors within 1/2 leave a gap of at least 99
and that the exact softmax average of bits is then within `2^-85` of the intended bit.
The rational score analysis is checked by Python; in Lean, the bound is the `ScoreBound`
hypothesis of the float64 theorems. The float64 model of the runner (`FloatMLP.lean`,
`FloatAttn.lean`, `FloatRun.lean`) covers the rest: max subtraction, `exp` (under `ExpModel`),
normalization, the weighted sum, the projections, the MLP, the residual additions, the embedding
and the readout.

## Reproduce

Requirements: PowerShell 7 (`pwsh`; on Windows, `winget install Microsoft.PowerShell`), Python 3.10+ with NumPy, `elan` (it installs the pinned Lean toolchain), git, and optionally a TeX
distribution for the paper.

```
git clone https://github.com/mbzuai-oryx/LoopedWSP ../vendor/LoopedWSP
git -C ../vendor/LoopedWSP checkout 2752cd9f2d2e1e3e30e6686b3dbc23d8bcab875c
pwsh scripts/reproduce.ps1
```

On Windows, clone into a short path (for example `C:\vlw`) or enable long paths: Mathlib's build files nest
deeply, and with the default 260-character limit the cache fails to unpack ("The system cannot find the path
specified").

Pass `-SkipMathlibCache` to use an already populated Mathlib cache without fetching it again.
The script builds the paper when `latexmk` is available. You can also compile it with
`tectonic main.tex` from `paper/`.

## License and credit

Daniel Alvarez Martínez and Benjamín Del Arco Nava are the authors. Claude Opus 5.5 assisted with the Lean formalization
and initial manuscript. GPT-6.2 Sol assisted with reproduction checks, manuscript revision, and preparation
of the public artifact. We also acknowledge assistance from GitHub Copilot.

MIT. The maze weights are © the LoopedWSP authors (MIT). Cite their work (see `paper/refs.bib`) whenever you cite
this one.
