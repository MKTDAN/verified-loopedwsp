import VerifiedLoopedWSP.RealNet

namespace VerifiedLoopedWSP

open Real Finset

/-- Entrywise score errors of at most one half preserve at least 99 of a 100-point gap. -/
theorem score_gap_under_error {ι : Type*} (ideal computed : ι → ℝ) (w : ι)
    (hgap : ∀ j, j ≠ w → ideal j + 100 ≤ ideal w)
    (herr : ∀ j, |computed j - ideal j| ≤ 1 / 2) :
    ∀ j, j ≠ w → computed j + 99 ≤ computed w := by
  intro j hj
  have ha := (abs_le.mp (herr w)).1
  have hb := (abs_le.mp (herr j)).2
  linarith [hgap j hj]

private theorem exp_neg_99_le : exp (-99) ≤ ((2 : ℝ) ^ 99)⁻¹ := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have h99 : (2 : ℝ) ^ 99 ≤ exp 99 := by
    calc (2 : ℝ) ^ 99 ≤ exp 1 ^ 99 := pow_le_pow_left₀ (by norm_num) h2 99
      _ = exp 99 := by rw [← exp_nat_mul]; norm_num
  rw [exp_neg]
  exact inv_anti₀ (by positivity) h99

/-- A conditional bound for exact softmax on perturbed scores, before rounding softmax or
the weighted sum. The cell count covers square mazes through side 128. -/
theorem perturbed_softmax_avg_close {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ideal computed x : ι → ℝ) (w : ι) (hcard : Fintype.card ι ≤ 16384)
    (hgap : ∀ j, j ≠ w → ideal j + 100 ≤ ideal w)
    (herr : ∀ j, |computed j - ideal j| ≤ 1 / 2)
    (hx : ∀ j, |x j - x w| ≤ 1) :
    |∑ j, softmax computed j * x j - x w| ≤ ((2 : ℝ) ^ 85)⁻¹ := by
  have hcardR : (Fintype.card ι : ℝ) ≤ 16384 := by exact_mod_cast hcard
  calc
    _ ≤ (Fintype.card ι - 1 : ℝ) * exp (-99) :=
      softmax_avg_close computed x w 99 (score_gap_under_error ideal computed w hgap herr) hx
    _ ≤ (16384 : ℝ) * ((2 : ℝ) ^ 99)⁻¹ :=
      mul_le_mul (by linarith) exp_neg_99_le (exp_pos _).le (by norm_num)
    _ = ((2 : ℝ) ^ 85)⁻¹ := by norm_num

end VerifiedLoopedWSP
