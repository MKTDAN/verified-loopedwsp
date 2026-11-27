import VerifiedLoopedWSP.Weights

/-!
# Layer B, part 1: what the published MLP computes

Each theorem pins down one output coordinate of `h + MLP(h)` for the published weights (`mazeMLP`, generated from
`maze.npz`), in exact integer arithmetic (`step2` is twice the update). Inputs are the state right after
attention. Coordinates:

* `4` wall flag; `7 8 9` the cell's distance mod 3 (one-hot; all zero = not yet reached);
* `10 11 12 13` the pointer to the neighbour below, left, right, above (D L R U); `14` the path flag;
* for neighbour `k` (0 D, 1 L, 2 R, 3 U), scratch `15+5k .. 19+5k` = that neighbour's three mod bits, its path
  flag, and whether its pointer points back at this cell (written there by attention head `k`).

The statements hold for **every** 0/1 input, not only for states the network reaches; the scratch and pointer
clean-up hold for every integer input. Proofs are mechanical (`simp` then `omega`).
-/

namespace VerifiedLoopedWSP

/-- The state coordinates the MLP reads all hold 0 or 1 (as integer bounds, which `omega` handles without case splits). -/
def Binary (h : Nat → Int) : Prop := ∀ i, 4 ≤ i → i ≤ 34 → 0 ≤ h i ∧ h i ≤ 1

/-- Wave step: an open, unreached cell with a neighbour labelled `2` gets label `0`; other cells keep their label. -/
theorem mlp_m0 (h : Nat → Int) (hb : Binary h) :
    step2 mazeMLP h 7 = 2 * (h 7 + if h 4 = 0 ∧ h 7 = 0 ∧ h 8 = 0 ∧ h 9 = 0 ∧ (h 17 = 1 ∨ h 22 = 1 ∨ h 27 = 1 ∨ h 32 = 1) then 1 else 0) := by
  have b4 := hb 4 (by omega) (by omega)
  have b7 := hb 7 (by omega) (by omega)
  have b8 := hb 8 (by omega) (by omega)
  have b9 := hb 9 (by omega) (by omega)
  have b17 := hb 17 (by omega) (by omega)
  have b22 := hb 22 (by omega) (by omega)
  have b27 := hb 27 (by omega) (by omega)
  have b32 := hb 32 (by omega) (by omega)
  simp [step2, mlp2, mazeMLP, coef, dot, relu]
  (repeat' split) <;> omega

/-- Wave step: an open, unreached cell with a neighbour labelled `0` gets label `1`; other cells keep their label. -/
theorem mlp_m1 (h : Nat → Int) (hb : Binary h) :
    step2 mazeMLP h 8 = 2 * (h 8 + if h 4 = 0 ∧ h 7 = 0 ∧ h 8 = 0 ∧ h 9 = 0 ∧ (h 15 = 1 ∨ h 20 = 1 ∨ h 25 = 1 ∨ h 30 = 1) then 1 else 0) := by
  have b4 := hb 4 (by omega) (by omega)
  have b7 := hb 7 (by omega) (by omega)
  have b8 := hb 8 (by omega) (by omega)
  have b9 := hb 9 (by omega) (by omega)
  have b15 := hb 15 (by omega) (by omega)
  have b20 := hb 20 (by omega) (by omega)
  have b25 := hb 25 (by omega) (by omega)
  have b30 := hb 30 (by omega) (by omega)
  simp [step2, mlp2, mazeMLP, coef, dot, relu]
  (repeat' split) <;> omega

/-- Wave step: an open, unreached cell with a neighbour labelled `1` gets label `2`; other cells keep their label. -/
theorem mlp_m2 (h : Nat → Int) (hb : Binary h) :
    step2 mazeMLP h 9 = 2 * (h 9 + if h 4 = 0 ∧ h 7 = 0 ∧ h 8 = 0 ∧ h 9 = 0 ∧ (h 16 = 1 ∨ h 21 = 1 ∨ h 26 = 1 ∨ h 31 = 1) then 1 else 0) := by
  have b4 := hb 4 (by omega) (by omega)
  have b7 := hb 7 (by omega) (by omega)
  have b8 := hb 8 (by omega) (by omega)
  have b9 := hb 9 (by omega) (by omega)
  have b16 := hb 16 (by omega) (by omega)
  have b21 := hb 21 (by omega) (by omega)
  have b26 := hb 26 (by omega) (by omega)
  have b31 := hb 31 (by omega) (by omega)
  simp [step2, mlp2, mazeMLP, coef, dot, relu]
  (repeat' split) <;> omega

/-- Pointer `D` is recomputed from scratch: it is set when neighbour `D` is one step closer (label one less mod 3) and no earlier direction in D L R U order is. The old value is erased whatever it was. -/
theorem mlp_ptrD (h : Nat → Int) (hb : Binary h) :
    step2 mazeMLP h 10 = 2 * ((if h 7 = 1 ∧ h 17 = 1 then 1 else 0) + (if h 8 = 1 ∧ h 15 = 1 then 1 else 0) + (if h 9 = 1 ∧ h 16 = 1 then 1 else 0)) := by
  have b7 := hb 7 (by omega) (by omega)
  have b8 := hb 8 (by omega) (by omega)
  have b9 := hb 9 (by omega) (by omega)
  have b15 := hb 15 (by omega) (by omega)
  have b16 := hb 16 (by omega) (by omega)
  have b17 := hb 17 (by omega) (by omega)
  simp [step2, mlp2, mazeMLP, coef, dot, relu]
  (repeat' split) <;> omega

/-- Pointer `L` is recomputed from scratch: it is set when neighbour `L` is one step closer (label one less mod 3) and no earlier direction in D L R U order is. The old value is erased whatever it was. -/
theorem mlp_ptrL (h : Nat → Int) (hb : Binary h) :
    step2 mazeMLP h 11 = 2 * ((if h 7 = 1 ∧ h 17 = 0 ∧ h 22 = 1 then 1 else 0) + (if h 8 = 1 ∧ h 15 = 0 ∧ h 20 = 1 then 1 else 0) + (if h 9 = 1 ∧ h 16 = 0 ∧ h 21 = 1 then 1 else 0)) := by
  have b7 := hb 7 (by omega) (by omega)
  have b8 := hb 8 (by omega) (by omega)
  have b9 := hb 9 (by omega) (by omega)
  have b15 := hb 15 (by omega) (by omega)
  have b16 := hb 16 (by omega) (by omega)
  have b17 := hb 17 (by omega) (by omega)
  have b20 := hb 20 (by omega) (by omega)
  have b21 := hb 21 (by omega) (by omega)
  have b22 := hb 22 (by omega) (by omega)
  simp [step2, mlp2, mazeMLP, coef, dot, relu]
  (repeat' split) <;> omega

/-- Pointer `R` is recomputed from scratch: it is set when neighbour `R` is one step closer (label one less mod 3) and no earlier direction in D L R U order is. The old value is erased whatever it was. -/
theorem mlp_ptrR (h : Nat → Int) (hb : Binary h) :
    step2 mazeMLP h 12 = 2 * ((if h 7 = 1 ∧ h 17 = 0 ∧ h 22 = 0 ∧ h 27 = 1 then 1 else 0) + (if h 8 = 1 ∧ h 15 = 0 ∧ h 20 = 0 ∧ h 25 = 1 then 1 else 0) + (if h 9 = 1 ∧ h 16 = 0 ∧ h 21 = 0 ∧ h 26 = 1 then 1 else 0)) := by
  have b7 := hb 7 (by omega) (by omega)
  have b8 := hb 8 (by omega) (by omega)
  have b9 := hb 9 (by omega) (by omega)
  have b15 := hb 15 (by omega) (by omega)
  have b16 := hb 16 (by omega) (by omega)
  have b17 := hb 17 (by omega) (by omega)
  have b20 := hb 20 (by omega) (by omega)
  have b21 := hb 21 (by omega) (by omega)
  have b22 := hb 22 (by omega) (by omega)
  have b25 := hb 25 (by omega) (by omega)
  have b26 := hb 26 (by omega) (by omega)
  have b27 := hb 27 (by omega) (by omega)
  simp [step2, mlp2, mazeMLP, coef, dot, relu]
  (repeat' split) <;> omega

-- The U pointer reads 15 inputs, so omega needs more than the default budget.
set_option maxHeartbeats 1600000 in
/-- Pointer `U` is recomputed from scratch: it is set when neighbour `U` is one step closer (label one less mod 3) and no earlier direction in D L R U order is. The old value is erased whatever it was. -/
theorem mlp_ptrU (h : Nat → Int) (hb : Binary h) :
    step2 mazeMLP h 13 = 2 * ((if h 7 = 1 ∧ h 17 = 0 ∧ h 22 = 0 ∧ h 27 = 0 ∧ h 32 = 1 then 1 else 0) + (if h 8 = 1 ∧ h 15 = 0 ∧ h 20 = 0 ∧ h 25 = 0 ∧ h 30 = 1 then 1 else 0) + (if h 9 = 1 ∧ h 16 = 0 ∧ h 21 = 0 ∧ h 26 = 0 ∧ h 31 = 1 then 1 else 0)) := by
  have b7 := hb 7 (by omega) (by omega)
  have b8 := hb 8 (by omega) (by omega)
  have b9 := hb 9 (by omega) (by omega)
  have b15 := hb 15 (by omega) (by omega)
  have b16 := hb 16 (by omega) (by omega)
  have b17 := hb 17 (by omega) (by omega)
  have b20 := hb 20 (by omega) (by omega)
  have b21 := hb 21 (by omega) (by omega)
  have b22 := hb 22 (by omega) (by omega)
  have b25 := hb 25 (by omega) (by omega)
  have b26 := hb 26 (by omega) (by omega)
  have b27 := hb 27 (by omega) (by omega)
  have b30 := hb 30 (by omega) (by omega)
  have b31 := hb 31 (by omega) (by omega)
  have b32 := hb 32 (by omega) (by omega)
  simp [step2, mlp2, mazeMLP, coef, dot, relu]
  (repeat' split) <;> omega

/-- Path tracing: a cell joins the path when a neighbour on the path points at it. -/
theorem mlp_path (h : Nat → Int) (hb : Binary h) :
    step2 mazeMLP h 14 = 2 * (h 14 + (if h 14 = 0 ∧ h 18 = 1 ∧ h 19 = 1 then 1 else 0) + (if h 14 = 0 ∧ h 23 = 1 ∧ h 24 = 1 then 1 else 0) + (if h 14 = 0 ∧ h 28 = 1 ∧ h 29 = 1 then 1 else 0) + (if h 14 = 0 ∧ h 33 = 1 ∧ h 34 = 1 then 1 else 0)) := by
  have b14 := hb 14 (by omega) (by omega)
  have b18 := hb 18 (by omega) (by omega)
  have b19 := hb 19 (by omega) (by omega)
  have b23 := hb 23 (by omega) (by omega)
  have b24 := hb 24 (by omega) (by omega)
  have b28 := hb 28 (by omega) (by omega)
  have b29 := hb 29 (by omega) (by omega)
  have b33 := hb 33 (by omega) (by omega)
  have b34 := hb 34 (by omega) (by omega)
  simp [step2, mlp2, mazeMLP, coef, dot, relu]
  (repeat' split) <;> omega

/-- **Absorption.** The MLP erases every scratch coordinate exactly, whatever (integer) value attention left
there. This is why attention's tiny off-target mass never accumulates across loops. -/
theorem mlp_scratch_cleared (h : Nat → Int) (o : Nat) (h1 : 15 ≤ o) (h2 : o ≤ 34) :
    step2 mazeMLP h o = 0 := by
  have : o = 15 ∨ o = 16 ∨ o = 17 ∨ o = 18 ∨ o = 19 ∨ o = 20 ∨ o = 21 ∨ o = 22 ∨ o = 23 ∨ o = 24 ∨ o = 25 ∨ o = 26 ∨ o = 27 ∨ o = 28 ∨ o = 29 ∨ o = 30 ∨ o = 31 ∨ o = 32 ∨ o = 33 ∨ o = 34 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [step2, mlp2, mazeMLP, coef, dot, relu] <;> omega

end VerifiedLoopedWSP
