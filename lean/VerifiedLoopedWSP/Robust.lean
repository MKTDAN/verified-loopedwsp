import Mathlib.Analysis.SpecialFunctions.Exp
import VerifiedLoopedWSP.Network

/-!
# The published MLP over the reals absorbs small perturbations exactly

Softmax attention is not exactly one-hot. Real attention therefore writes the intended neighbour values into
the scratch slots **plus** a tiny error. This file shows that the published MLP removes that error **exactly**.

`robust_step`: let `b` be any integer state and `e` an error that is zero outside the scratch slots `15 .. 34`
and at most `δ ≤ 1/128` in absolute value. Then the real-number MLP applied to `b + e` returns exactly the
integer result (`step2 mazeMLP b`, halved), in every coordinate.

Why it holds. The MLP is a list of blocks (`mazeBlocks_flatten`).
* A **pair** is a neuron `z` together with a partner `z - 1` that has the opposite output, contributing
  `relu z - relu (z - 1)`. All its input weights are even and its doubled bias is `3 mod 4`, so on an integer
  state `z` is an odd multiple of `1/2` that never lies in `(0, 1)`. A perturbation of size `< 1/2` therefore
  moves both arguments without crossing a kink, and the difference is unchanged.
* A **clean-up** block on coordinate `i` contributes `-(relu x - relu (-x)) = -x` with `x = h i`, for any real
  `x`, so it erases the error together with the value.
-/

namespace VerifiedLoopedWSP

theorem mazeBlocks_flatten : (mazeBlocks.map Block.toList).flatten = mazeMLP := by decide

noncomputable section

def reluR (x : ℝ) : ℝ := max x 0

def dotR : List (Nat × Int) → (Nat → ℝ) → ℝ
  | [], _ => 0
  | (i, w) :: l, h => (w : ℝ) * h i + dotR l h

/-- The MLP over the reals: sum over neurons of `W2[j, o] * relu(b1_j + (h W1)_j)`. -/
def mlpR : List Neuron → (Nat → ℝ) → Nat → ℝ
  | [], _, _ => 0
  | n :: ns, h, o => (coef n.outs o : ℝ) * reluR ((n.bias2 : ℝ) / 2 + dotR n.ins h) + mlpR ns h o

/-- `h + MLP(h)` over the reals. -/
def stepR (ns : List Neuron) (h : Nat → ℝ) (o : Nat) : ℝ := h o + mlpR ns h o

end

theorem mlp2_append (l₁ l₂ : List Neuron) (h : Nat → Int) (o : Nat) :
    mlp2 (l₁ ++ l₂) h o = mlp2 l₁ h o + mlp2 l₂ h o := by
  induction l₁ with
  | nil => simp [mlp2]
  | cons n l ih => simp [mlp2, ih]; ring

theorem mlpR_append (l₁ l₂ : List Neuron) (h : Nat → ℝ) (o : Nat) :
    mlpR (l₁ ++ l₂) h o = mlpR l₁ h o + mlpR l₂ h o := by
  induction l₁ with
  | nil => simp [mlpR]
  | cons n l ih => simp [mlpR, ih]; ring

theorem dotR_add (l : List (Nat × Int)) (b : Nat → Int) (e : Nat → ℝ) :
    dotR l (fun i => (b i : ℝ) + e i) = (dot l b : ℝ) + dotR l e := by
  induction l with
  | nil => simp [dotR, dot]
  | cons q l ih => obtain ⟨i, w⟩ := q; simp [dotR, dot, ih]; ring

/-- Sum of absolute input weights. -/
def absSum : List (Nat × Int) → Int
  | [] => 0
  | (_, w) :: l => |w| + absSum l

theorem dotR_bound (l : List (Nat × Int)) (e : Nat → ℝ) {δ : ℝ} (he : ∀ i, |e i| ≤ δ) :
    |dotR l e| ≤ (absSum l : ℝ) * δ := by
  induction l with
  | nil => simp [dotR, absSum]
  | cons q l ih =>
    obtain ⟨i, w⟩ := q
    simp only [dotR, absSum]
    push_cast
    calc |(w : ℝ) * e i + dotR l e| ≤ |(w : ℝ) * e i| + |dotR l e| := abs_add_le _ _
      _ ≤ |(w : ℝ)| * δ + (absSum l : ℝ) * δ := by
          rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)) ih
      _ = (|(w : ℝ)| + (absSum l : ℝ)) * δ := by ring

theorem dot_even (l : List (Nat × Int)) (b : Nat → Int) (h : ∀ q ∈ l, 2 ∣ q.2) : 2 ∣ dot l b := by
  induction l with
  | nil => simp [dot]
  | cons q l ih =>
    obtain ⟨i, w⟩ := q
    simp only [dot]
    exact dvd_add (dvd_mul_of_dvd_left (h (i, w) List.mem_cons_self) _)
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem coef_neg (l : List (Nat × Int)) (o : Nat) :
    coef (l.map fun q => (q.1, -q.2)) o = - coef l o := by
  induction l with
  | nil => simp [coef]
  | cons q l ih => obtain ⟨i, w⟩ := q; simp [coef, ih]; split <;> ring

/-- A pair block is exact under perturbations of its pre-activation below `1/2`. -/
theorem pair_real (n : Neuron) (hb2 : n.bias2 % 4 = 3) (hev : ∀ q ∈ n.ins, 2 ∣ q.2)
    (b : Nat → Int) (e : Nat → ℝ) (heta : |dotR n.ins e| < 1 / 2) (o : Nat) :
    2 * mlpR (Block.pair n).toList (fun i => (b i : ℝ) + e i) o =
      (mlp2 (Block.pair n).toList b o : ℝ) := by
  simp only [Block.toList, mlpR, mlp2, partner, coef_neg, dotR_add]
  have hd := dot_even n.ins b hev
  set Z : Int := n.bias2 + 2 * dot n.ins b with hZ
  have hZ4 : 3 ≤ Z ∨ Z ≤ -1 := by omega
  set η := dotR n.ins e
  have hη := abs_lt.mp heta
  have hZr : (n.bias2 : ℝ) / 2 + ((dot n.ins b : ℤ) + η) = (Z : ℝ) / 2 + η := by
    rw [hZ]; push_cast; ring
  have hZr' : ((n.bias2 - 2 : ℤ) : ℝ) / 2 + ((dot n.ins b : ℤ) + η) = (Z : ℝ) / 2 - 1 + η := by
    rw [hZ]; push_cast; ring
  rw [hZr, hZr']
  have h1 : n.bias2 - 2 + 2 * dot n.ins b = Z - 2 := by omega
  rw [h1]
  simp only [reluR, relu]
  rcases hZ4 with h | h
  · have hr : (3 : ℝ) ≤ Z := by exact_mod_cast h
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by omega),
      max_eq_left (by omega)]
    push_cast; ring
  · have hr : (Z : ℝ) ≤ -1 := by exact_mod_cast h
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by omega),
      max_eq_right (by omega)]
    simp

theorem relu_sub_relu_neg (x : ℝ) : reluR x - reluR (-x) = x := by
  simp only [reluR]
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem clean_real (i : Nat) (h : Nat → ℝ) (o : Nat) :
    mlpR (Block.clean i).toList h o = - (if i = o then h i else 0) := by
  simp only [Block.toList, mlpR, coef, dotR]
  split
  · have := relu_sub_relu_neg (h i)
    push_cast
    simp only [zero_div, zero_add, add_zero, one_mul, neg_mul, ← sub_eq_neg_add] at *
    linarith [this]
  · simp

theorem clean_int (i : Nat) (b : Nat → Int) (o : Nat) :
    mlp2 (Block.clean i).toList b o = - (if i = o then 2 * b i else 0) := by
  simp only [Block.toList, mlp2, coef, dot, relu]
  split
  · simp; omega
  · simp

/-- Structural facts about a block that the robustness proof needs (checked for the maze by `decide`). -/
def Block.ok : Block → Prop
  | .pair n => n.bias2 % 4 = 3 ∧ (∀ q ∈ n.ins, 2 ∣ q.2) ∧ absSum n.ins ≤ 40
  | .clean _ => True

instance : DecidablePred Block.ok := fun blk => by cases blk <;> unfold Block.ok <;> infer_instance

theorem mazeBlocks_ok : ∀ blk ∈ mazeBlocks, Block.ok blk := by decide

/-- How many clean-up blocks act on coordinate `o`. -/
def cleanCount : List Block → Nat → Int
  | [], _ => 0
  | .clean i :: bs, o => (if i = o then 1 else 0) + cleanCount bs o
  | .pair _ :: bs, o => cleanCount bs o

theorem blocks_real (bs : List Block) (hok : ∀ blk ∈ bs, Block.ok blk) (b : Nat → Int) (e : Nat → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : 40 * δ < 1 / 2) (he : ∀ i, |e i| ≤ δ) (o : Nat) :
    2 * mlpR (bs.map Block.toList).flatten (fun i => (b i : ℝ) + e i) o =
      (mlp2 (bs.map Block.toList).flatten b o : ℝ) - 2 * (cleanCount bs o : ℝ) * e o := by
  induction bs with
  | nil => simp [mlpR, mlp2, cleanCount]
  | cons blk bs ih =>
    have ih' := ih (fun x hx => hok x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.flatten_cons, mlpR_append, mlp2_append]
    push_cast
    cases blk with
    | pair n =>
      obtain ⟨hb2, hev, habs⟩ := hok (.pair n) List.mem_cons_self
      have hbound := dotR_bound n.ins e he
      have habs' : (absSum n.ins : ℝ) ≤ 40 := by exact_mod_cast habs
      have heta : |dotR n.ins e| < 1 / 2 := by nlinarith
      have hp := pair_real n hb2 hev b e heta o
      simp only [cleanCount]
      linarith
    | clean i =>
      rw [mul_add, clean_real, clean_int, ih']
      simp only [cleanCount]
      split
      · next h => subst h; push_cast; ring
      · simp

/-- The maze MLP has exactly one clean-up block on each scratch coordinate. -/
theorem cleanCount_scratch : ∀ o, 15 ≤ o → o ≤ 34 → cleanCount mazeBlocks o = 1 := by
  intro o h1 h2
  rcases (by omega : o = 15 ∨ o = 16 ∨ o = 17 ∨ o = 18 ∨ o = 19 ∨ o = 20 ∨ o = 21 ∨ o = 22 ∨ o = 23 ∨
    o = 24 ∨ o = 25 ∨ o = 26 ∨ o = 27 ∨ o = 28 ∨ o = 29 ∨ o = 30 ∨ o = 31 ∨ o = 32 ∨ o = 33 ∨ o = 34) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

/-- **Robustness.** Any integer state `b`, plus an error `e` that lives only in the scratch slots and is at most
`δ ≤ 1/128`: the real-number MLP returns exactly the integer result, in every coordinate. -/
theorem robust_step (b : Nat → Int) (e : Nat → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 128)
    (he : ∀ i, |e i| ≤ δ) (hsupp : ∀ i, e i ≠ 0 → 15 ≤ i ∧ i ≤ 34) (o : Nat) :
    2 * stepR mazeMLP (fun i => (b i : ℝ) + e i) o = (step2 mazeMLP b o : ℝ) := by
  have h := blocks_real mazeBlocks mazeBlocks_ok b e hδ (by linarith) he o
  rw [mazeBlocks_flatten] at h
  simp only [stepR, step2]
  push_cast
  by_cases ho : e o = 0
  · rw [ho] at h ⊢; linarith
  · have := cleanCount_scratch o (hsupp o ho).1 (hsupp o ho).2
    rw [this] at h
    push_cast at h
    linarith

end VerifiedLoopedWSP
