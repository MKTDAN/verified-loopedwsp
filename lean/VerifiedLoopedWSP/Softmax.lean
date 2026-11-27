import Mathlib.Analysis.SpecialFunctions.Exp
import VerifiedLoopedWSP.Attention

/-!
# Layer B, part 4: from a score gap to near-one-hot attention (real numbers)

`attention_gap` shows every head's best key beats every other key by at least `100` in the published units.
Here, over the reals: if one score beats all others by `G`, softmax gives every other key weight at most
`exp (-G)` and the winner weight at least `1 - (N - 1) exp (-G)`. With `G = 100` and an `n × n` maze,
the winner gets at least `1 - n² e^{-100}`. That is above `1 - 10^{-35}` for every maze up to `10^4 × 10^4` (`10^8 e^{-100} ≈ 3.7e-36`).
-/

namespace VerifiedLoopedWSP

open Real Finset

variable {ι : Type*} [Fintype ι]

/-- Softmax weight of `j`. -/
noncomputable def softmax (s : ι → ℝ) (j : ι) : ℝ := exp (s j) / ∑ i, exp (s i)

theorem sum_exp_pos (s : ι → ℝ) (w : ι) : 0 < ∑ i, exp (s i) :=
  lt_of_lt_of_le (exp_pos (s w)) (single_le_sum (fun i _ => (exp_pos (s i)).le) (mem_univ w))

/-- Every key that loses by at least `G` gets softmax weight at most `exp (-G)`. -/
theorem softmax_le_of_gap (s : ι → ℝ) (w j : ι) (G : ℝ) (hj : s j + G ≤ s w) :
    softmax s j ≤ exp (-G) := by
  unfold softmax
  have hw : exp (s w) ≤ ∑ i, exp (s i) :=
    single_le_sum (fun i _ => (exp_pos (s i)).le) (mem_univ w)
  calc exp (s j) / ∑ i, exp (s i) ≤ exp (s j) / exp (s w) :=
        div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) hw
    _ = exp (s j - s w) := (exp_sub _ _).symm
    _ ≤ exp (-G) := exp_le_exp.mpr (by linarith)

theorem softmax_sum (s : ι → ℝ) (w : ι) : ∑ j, softmax s j = 1 := by
  unfold softmax
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ (sum_exp_pos s w).ne']

/-- If `w` beats every other key by at least `G`, it gets softmax weight at least `1 - (N - 1) exp (-G)`. -/
theorem softmax_winner_ge [DecidableEq ι] (s : ι → ℝ) (w : ι) (G : ℝ) (hgap : ∀ j, j ≠ w → s j + G ≤ s w) :
    1 - (Fintype.card ι - 1 : ℝ) * exp (-G) ≤ softmax s w := by
  have hsplit := softmax_sum s w
  rw [← add_sum_erase _ _ (mem_univ w)] at hsplit
  have hrest : ∑ j ∈ univ.erase w, softmax s j ≤ ∑ j ∈ univ.erase w, exp (-G) :=
    sum_le_sum fun j hj => softmax_le_of_gap s w j G (hgap j (ne_of_mem_erase hj))
  rw [sum_const, card_erase_of_mem (mem_univ w), card_univ, nsmul_eq_mul] at hrest
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨w⟩
  rw [Nat.cast_sub (by exact_mod_cast hcard)] at hrest
  push_cast at hrest
  linarith

/-- **Hard attention for the published maze heads.** For a query cell `(r, c)` of an `n × n` maze and head
`k`, use the published scores `100 * score`, as given by `headScore_eq`. Every key other than the intended
neighbour (or the cell itself on the border) gets weight at most `e^{-100}`. -/
theorem maze_attention_off_target (n r c : Int) (k : Nat) (hk4 : k < 4)
    (hr : 0 ≤ r ∧ r < n) (hc : 0 ≤ c ∧ c < n)
    (keys : ι → Int × Int) (hkeys : ∀ j, 0 ≤ (keys j).1 ∧ (keys j).1 < n ∧ 0 ≤ (keys j).2 ∧ (keys j).2 < n)
    (w j : ι) (hw : keys w = (clampI n (r + dr k), clampI n (c + dc k)))
    (hj : keys j ≠ keys w) :
    softmax (fun i => (100 * score (r + dr k) (c + dc k) (keys i).1 (keys i).2 : ℝ)) j ≤ exp (-100) := by
  apply softmax_le_of_gap _ w j 100
  have hne : ¬ ((keys j).1 = clampI n (r + dr k) ∧ (keys j).2 = clampI n (c + dc k)) := by
    rintro ⟨h1, h2⟩
    exact hj (by rw [hw]; exact Prod.ext h1 h2)
  have hk := hkeys j
  have g := attention_gap n r c (keys j).1 (keys j).2 k hk4 hr hc ⟨hk.1, hk.2.1⟩ ⟨hk.2.2.1, hk.2.2.2⟩ hne
  rw [hw]
  have g' : ((score (r + dr k) (c + dc k) (keys j).1 (keys j).2 : ℤ) : ℝ) + 1 ≤
      ((score (r + dr k) (c + dc k) (clampI n (r + dr k)) (clampI n (c + dc k)) : ℤ) : ℝ) := by
    exact_mod_cast g
  simp only
  linarith

end VerifiedLoopedWSP
