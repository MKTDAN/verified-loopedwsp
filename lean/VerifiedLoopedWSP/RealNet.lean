import VerifiedLoopedWSP.Robust
import VerifiedLoopedWSP.Softmax
import VerifiedLoopedWSP.Grid2D

/-!
# The real-number network: softmax attention over all cells, then the MLP

`runR` is the published block over the reals:
`H ← H + (concat_k softmax(q_k k_kᵀ / √8) (H W_v)_k) W_o`, then `H ← H + relu(H W1 + b1) W2`.
It runs on every cell of an `n × n` maze, with no masking. The query and key weights are the published ones
read as exact multiples of `100 √8` (`Weights.lean`), so the score of head `k` is `100 * headScore`.

`real_run_eq_ideal`: for mazes with `n² ≤ 2^90`, the real run equals the integer run of `stateVec` (labels,
pointers and path from `Path.lean`) **exactly**, at every loop, in every coordinate. The argument:
* attention puts weight `≥ 1 - (n² - 1) e^{-100}` on the cell `gridNb` selects (`attention_gap`, `Softmax.lean`),
  so each scratch value is off by at most `(n² - 1) e^{-100} ≤ 1/128`;
* attention writes only the scratch slots (`attnR_eq`);
* the MLP removes such an error exactly (`robust_step`) and computes the next integer state (`net_step`).
-/

namespace VerifiedLoopedWSP

open Real Finset

universe u

variable {V : Type u} [Fintype V]

noncomputable section

/-- Coordinate `o` of `h W` for a sparse integer matrix, over the reals. -/
def colR : List (Nat × Nat × Int) → (Nat → ℝ) → Nat → ℝ
  | [], _, _ => 0
  | (i, o', w) :: l, h, o => (if o' = o then (w : ℝ) * h i else 0) + colR l h o

/-- Head `k`'s attention score `q · k / √8`: the query weights are `100 √8` times `mazeWq`. -/
def scoreR (k : Nat) (hq hk : Nat → ℝ) : ℝ :=
  100 * [0, 1, 2, 3, 4, 5, 6, 7].foldr
    (fun d acc => colR mazeWq hq (8 * k + d) * colR mazeWk hk (8 * k + d) + acc) 0

/-- Head `k`'s attention weight from query cell `v` to key cell `j`. -/
def attnProb (H : V → Nat → ℝ) (k : Nat) (v j : V) : ℝ := softmax (fun j' => scoreR k (H v) (H j')) j

/-- `(concat_k P_k (H W_v)_k) W_o` at coordinate `o`: the value dimension `dim` belongs to head `dim / 8`. -/
def attnSum : List (Nat × Nat × Int) → (V → Nat → ℝ) → V → Nat → ℝ
  | [], _, _, _ => 0
  | (dim, o', w) :: l, H, v, o =>
    (if o' = o then (w : ℝ) * ∑ j, attnProb H (dim / 8) v j * colR mazeWv (H j) dim else 0) +
      attnSum l H v o

def attnR (H : V → Nat → ℝ) (v : V) (o : Nat) : ℝ := attnSum mazeWo H v o

/-- One loop of the published block over the reals. -/
def blockR (H : V → Nat → ℝ) (v : V) (o : Nat) : ℝ := stepR mazeMLP (fun i => H v i + attnR H v i) o

def runR (H0 : V → Nat → ℝ) : Nat → V → Nat → ℝ
  | 0 => H0
  | t + 1 => blockR (runR H0 t)

end

/-- The coordinate whose value attention copies into scratch slot `o`. -/
def srcCoord (o : Nat) : Nat :=
  if (o - 15) % 5 < 3 then 7 + (o - 15) % 5
  else if (o - 15) % 5 = 3 then 14 else 10 + (3 - (o - 15) / 5)

theorem attnSum_zero (l : List (Nat × Nat × Int)) (H : V → Nat → ℝ) (v : V) (o : Nat)
    (h : ∀ q ∈ l, q.2.1 ≠ o) : attnSum l H v o = 0 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨dim, o', w⟩ := q
    have h1 : o' ≠ o := h _ List.mem_cons_self
    simp [attnSum, h1, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem mazeWo_outs : ∀ q ∈ mazeWo, 15 ≤ q.2.1 ∧ q.2.1 ≤ 34 := by decide

/-- **Routing.** Attention writes only the scratch slots, and slot `o` receives the attention-weighted average,
over all cells, of coordinate `srcCoord o`, using head `(o - 15) / 5`. -/
theorem attnR_eq (H : V → Nat → ℝ) (v : V) (o : Nat) :
    attnR H v o = if 15 ≤ o ∧ o ≤ 34 then
      ∑ j, attnProb H ((o - 15) / 5) v j * H j (srcCoord o) else 0 := by
  split
  · next ho =>
    rcases (by omega : o = 15 ∨ o = 16 ∨ o = 17 ∨ o = 18 ∨ o = 19 ∨ o = 20 ∨ o = 21 ∨ o = 22 ∨ o = 23 ∨
      o = 24 ∨ o = 25 ∨ o = 26 ∨ o = 27 ∨ o = 28 ∨ o = 29 ∨ o = 30 ∨ o = 31 ∨ o = 32 ∨ o = 33 ∨
      o = 34) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
      simp [attnR, attnSum, mazeWo, mazeWv, colR, srcCoord]
  · next ho =>
    exact attnSum_zero _ H v o (fun q hq => by have := mazeWo_outs q hq; omega)

theorem colR_cast (l : List (Nat × Nat × Int)) (a : Nat → Int) (o : Nat) :
    colR l (fun i => (a i : ℝ)) o = (matCol l a o : ℝ) := by
  induction l with
  | nil => simp [colR, matCol]
  | cons q l ih =>
    obtain ⟨i, o', w⟩ := q
    simp only [colR, matCol, ih]
    split <;> push_cast <;> ring

theorem scoreR_cast (k : Nat) (a b : Nat → Int) :
    scoreR k (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) = 100 * (headScore k a b : ℝ) := by
  simp only [scoreR, headScore, List.foldr, colR_cast]
  push_cast
  ring

/-- Averaging with softmax weights moves a value by at most the total weight off the winner. -/
theorem softmax_avg_close {ι : Type*} [Fintype ι] [DecidableEq ι] (s x : ι → ℝ) (w : ι) (G : ℝ)
    (hgap : ∀ j, j ≠ w → s j + G ≤ s w) (hx : ∀ j, |x j - x w| ≤ 1) :
    |∑ j, softmax s j * x j - x w| ≤ (Fintype.card ι - 1 : ℝ) * exp (-G) := by
  have hsum := softmax_sum s w
  have e1 : ∑ j, softmax s j * x j - x w = ∑ j, softmax s j * (x j - x w) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul]
  rw [e1]
  have hpos : ∀ j, 0 ≤ softmax s j := fun j =>
    div_nonneg (exp_pos _).le (sum_exp_pos s w).le
  calc |∑ j, softmax s j * (x j - x w)| ≤ ∑ j, |softmax s j * (x j - x w)| := abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ univ.erase w, |softmax s j * (x j - x w)| := by
        rw [← add_sum_erase _ _ (mem_univ w)]; simp
    _ ≤ ∑ j ∈ univ.erase w, exp (-G) := by
        apply sum_le_sum
        intro j hj
        rw [abs_mul, abs_of_nonneg (hpos j)]
        calc softmax s j * |x j - x w| ≤ softmax s j * 1 := mul_le_mul_of_nonneg_left (hx j) (hpos j)
          _ ≤ exp (-G) := by rw [mul_one]; exact softmax_le_of_gap s w j G (hgap j (ne_of_mem_erase hj))
    _ = (Fintype.card ι - 1 : ℝ) * exp (-G) := by
        rw [sum_const, card_erase_of_mem (mem_univ w), card_univ, nsmul_eq_mul]
        have : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨w⟩
        rw [Nat.cast_sub this]; simp

theorem exp_neg_100_le : exp (-100) ≤ ((2 : ℝ) ^ 100)⁻¹ := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have h100 : (2 : ℝ) ^ 100 ≤ exp 100 := by
    calc (2 : ℝ) ^ 100 ≤ exp 1 ^ 100 := pow_le_pow_left₀ (by norm_num) h2 100
      _ = exp 100 := by rw [← exp_nat_mul]; norm_num
  rw [exp_neg]
  exact inv_anti₀ (by positivity) h100

end VerifiedLoopedWSP
