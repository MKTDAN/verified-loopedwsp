import VerifiedLoopedWSP.FloatCore
import VerifiedLoopedWSP.RealNet

/-!
# Float64, part 2: the published MLP in floating point

`MlpF rnd h h'` is one float64 MLP update as the upstream runner computes it,
`h' = (h + relu(h W1 + b1) W2) + b2` with `b2 = 0` and sparse `W1`, `W2`:

* each neuron's pre-activation sums its stored `W1` entries, each product rounded, in any order (`FSum`), then
  adds its bias with one more rounding (`PreF`);
* each output column sums its stored `W2` entries `w * relu z`, each product rounded, in any order; a column with
  no entries is `0` (`OutF`);
* the residual addition and the zero bias `b2` are each rounded.

`float_mlp_step`: if the input is an integer state `b` except that scratch slots whose ideal value is `0` may hold
a tiny float (at most `2^-115`), the float64 MLP returns **exactly** the ideal next state `step2 mazeMLP b / 2`,
in every coordinate.

Why. A neuron with a half-integer bias sums exact integers and tiny values; the bias absorbs the tiny part
(`fsum_exact_or_tiny`). A neuron with bias `0` either reads only exact coordinates, or is a clean-up neuron that
reads one scratch slot with weight `±1` and writes back to it. On a non-scratch coordinate every summand of the
output column is then exact (`fsum_exact`). On a scratch slot `x` the summands are `-relu x` and `relu (-x)`; one
of them is `0`, their sum is `-x` (`robust_step`, `mlp_scratch_cleared`), so the float sum is `-x`
(`fsum_single`) and the residual addition returns exactly `0`.
-/

namespace VerifiedLoopedWSP

open Real

/-! ## The model -/

/-- Float pre-activation `z` of neuron `n` on the float state `h`. -/
def PreF (rnd : ℝ → ℝ) (n : Neuron) (h : Nat → ℝ) (z : ℝ) : Prop :=
  ∃ S, FSum rnd (n.ins.map fun q => rnd ((q.2 : ℝ) * h q.1)) S ∧ z = rnd (S + (n.bias2 : ℝ) / 2)

/-- The rounded summands of output column `o`: one per stored `W2` entry `(o, w)` of a neuron with
pre-activation `z`, namely `w * relu z`. -/
def outLeaves (rnd : ℝ → ℝ) (nz : List (Neuron × ℝ)) (o : Nat) : List ℝ :=
  nz.flatMap fun p => (p.1.outs.filter fun q => q.1 = o).map fun q => rnd ((q.2 : ℝ) * max p.2 0)

/-- Float value `y` of output column `o`. -/
def OutF (rnd : ℝ → ℝ) (nz : List (Neuron × ℝ)) (o : Nat) (y : ℝ) : Prop :=
  (outLeaves rnd nz o = [] ∧ y = 0) ∨ FSum rnd (outLeaves rnd nz o) y

/-- One float64 MLP update of the published block, `h' = (h + relu(h W1 + b1) W2) + b2` with `b2 = 0`. -/
def MlpF (rnd : ℝ → ℝ) (h h' : Nat → ℝ) : Prop :=
  ∃ zs : List ℝ, List.Forall₂ (fun n z => PreF rnd n h z) mazeMLP zs ∧
    ∀ o, ∃ y, OutF rnd (mazeMLP.zip zs) o y ∧ h' o = rnd (rnd (h o + y) + 0)

/-- The tiny bound on attention leakage in a scratch slot, `2^-115`. -/
noncomputable def tauF : ℝ := ((2 : ℝ) ^ 115)⁻¹

/-- The float input to the MLP: the integer state `b`, except that a scratch slot whose ideal value is `0` may
hold a tiny float. -/
def NearInt (rnd : ℝ → ℝ) (b : Nat → Int) (h : Nat → ℝ) : Prop :=
  ∀ i, h i = b i ∨ (15 ≤ i ∧ i ≤ 34 ∧ b i = 0 ∧ |h i| ≤ tauF ∧ rnd (h i) = h i)

/-! ## Structure of the published MLP (checked by `decide`) -/

theorem mlp_outs_single : ∀ n ∈ mazeMLP, n.outs.length = 1 ∧ ∀ q ∈ n.outs, q.2 = 1 ∨ q.2 = -1 := by decide

theorem mlp_ins_small : ∀ n ∈ mazeMLP, n.ins.length ≤ 8 ∧ ∀ q ∈ n.ins, -8 ≤ q.2 ∧ q.2 ≤ 8 := by decide

theorem mlp_bias_small : ∀ n ∈ mazeMLP, -8 ≤ n.bias2 ∧ n.bias2 ≤ 8 := by decide

/-- Every neuron that writes a scratch slot is a clean-up neuron reading that slot with the opposite weight. -/
theorem mlp_scratch_writers : ∀ n ∈ mazeMLP, ∀ q ∈ n.outs, 15 ≤ q.1 → q.1 ≤ 34 →
    n.bias2 = 0 ∧ n.ins = [(q.1, -q.2)] := by decide

/-- A bias-`0` neuron that reads a scratch slot reads only that slot, with weight `±1`, and writes back to it. -/
theorem mlp_scratch_readers : ∀ n ∈ mazeMLP, n.bias2 = 0 → ∀ q ∈ n.ins, 15 ≤ q.1 → q.1 ≤ 34 →
    n.ins = [q] ∧ n.outs = [(q.1, -q.2)] ∧ (q.2 = 1 ∨ q.2 = -1) := by decide

/-! ## Constants -/

theorem etaRound_le : etaRound ≤ ((2 : ℝ) ^ 200)⁻¹ := by
  unfold etaRound
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- The tiny bound for MLP summands, `2^-111`. -/
noncomputable def cMlp : ℝ := ((2 : ℝ) ^ 111)⁻¹

theorem cMlp_pos : 0 ≤ cMlp := by unfold cMlp; positivity

theorem cMlp_eta : etaRound ≤ cMlp / 2 := by
  have := etaRound_le
  unfold cMlp
  have : ((2 : ℝ) ^ 200)⁻¹ ≤ ((2 : ℝ) ^ 111)⁻¹ / 2 := by norm_num
  linarith

theorem cMlp_small : cMlp * 2 ^ 51 ≤ ((2 : ℝ) ^ 60)⁻¹ := by unfold cMlp; norm_num

/-! ## The annotation: exact part `round (2 x)` -/

/-- The exact part of a summand, as a numerator of halves. -/
noncomputable def ex2 (x : ℝ) : ℤ := round (2 * x)

theorem ex2_half (k : ℤ) : ex2 ((k : ℝ) / 2) = k := by
  unfold ex2
  rw [show (2 : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, round_intCast]

theorem ex2_tiny {x : ℝ} (hx : |x| ≤ 1 / 8) : ex2 x = 0 := by
  unfold ex2
  rw [round_eq, Int.floor_eq_iff]
  have := abs_le.mp hx
  constructor <;> push_cast <;> linarith

theorem leafAbsSum_le (ex : ℝ → ℤ) (l : List ℝ) (M : ℤ) (h : ∀ x ∈ l, |ex x| ≤ M) :
    leafAbsSum ex l ≤ l.length * M := by
  unfold leafAbsSum
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    push_cast
    linarith

/-! ## Pre-activations -/

/-- A rounded input product `w * h i` is exactly `w * b i`, or tiny when `b i = 0`. -/
theorem leaf_in {rnd : ℝ → ℝ} (hR : RoundModel rnd) {b : Nat → Int} {h : Nat → ℝ}
    (hb : ∀ i, |b i| ≤ 2 ^ 20) (hin : NearInt rnd b h) (i : Nat) (w : Int) (hw : -8 ≤ w ∧ w ≤ 8) :
    LeafOK ex2 cMlp (rnd ((w : ℝ) * h i)) ∧ ex2 (rnd ((w : ℝ) * h i)) = 2 * w * b i := by
  have hbi := abs_le.mp (hb i)
  rcases hin i with he | ⟨-, -, hb0, ht, -⟩
  · have hk : (w : ℝ) * h i = ((2 * w * b i : ℤ) : ℝ) / 2 := by rw [he]; push_cast; ring
    have hq : |2 * w * b i| ≤ 2 ^ 42 := by
      rw [abs_le]; constructor <;> nlinarith
    rw [hk, hR.exact_half _ hq, ex2_half]
    exact ⟨Or.inl (by rw [ex2_half]), rfl⟩
  · -- tiny input: the product is tiny
    have hwr : |(w : ℝ)| ≤ 8 := by
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have hprod : |(w : ℝ) * h i| ≤ 8 * tauF := by
      rw [abs_mul]; exact mul_le_mul hwr ht (abs_nonneg _) (by norm_num)
    have htau : tauF = ((2 : ℝ) ^ 115)⁻¹ := rfl
    have hsmall : |(w : ℝ) * h i| ≤ 2 ^ 100 := by
      have : 8 * tauF ≤ 2 ^ 100 := by rw [htau]; norm_num
      linarith
    have hr := hR.rel _ hsmall
    have he := etaRound_le
    have hx : |rnd ((w : ℝ) * h i)| ≤ cMlp := by
      have h1 : |rnd ((w : ℝ) * h i)| ≤ |(w : ℝ) * h i| + |rnd ((w : ℝ) * h i) - (w : ℝ) * h i| := by
        have := abs_add_le (rnd ((w : ℝ) * h i) - (w : ℝ) * h i) ((w : ℝ) * h i)
        simp only [sub_add_cancel] at this; linarith
      have h2 : ((2 : ℝ) ^ 53)⁻¹ * |(w : ℝ) * h i| ≤ ((2 : ℝ) ^ 53)⁻¹ * (8 * tauF) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      have h3 : 8 * tauF + ((2 : ℝ) ^ 53)⁻¹ * (8 * tauF) + ((2 : ℝ) ^ 200)⁻¹ ≤ cMlp := by
        rw [htau]; unfold cMlp; norm_num
      linarith
    have hz : ex2 (rnd ((w : ℝ) * h i)) = 0 :=
      ex2_tiny (hx.trans (by unfold cMlp; norm_num))
    refine ⟨Or.inr ⟨hz, hx⟩, ?_⟩
    rw [hz, hb0]; ring

theorem leaves_in {rnd : ℝ → ℝ} (hR : RoundModel rnd) {b : Nat → Int} {h : Nat → ℝ}
    (hb : ∀ i, |b i| ≤ 2 ^ 20) (hin : NearInt rnd b h) (l : List (Nat × Int))
    (hw : ∀ q ∈ l, -8 ≤ q.2 ∧ q.2 ≤ 8) :
    (∀ x ∈ l.map (fun q => rnd ((q.2 : ℝ) * h q.1)), LeafOK ex2 cMlp x) ∧
      leafExactSum ex2 (l.map fun q => rnd ((q.2 : ℝ) * h q.1)) = 2 * dot l b ∧
      (∀ x ∈ l.map (fun q => rnd ((q.2 : ℝ) * h q.1)), |ex2 x| ≤ 2 ^ 25) := by
  induction l with
  | nil => simp [leafExactSum, dot]
  | cons q l ih =>
    obtain ⟨i, w⟩ := q
    have hq := hw (i, w) List.mem_cons_self
    obtain ⟨ok, ex⟩ := leaf_in hR hb hin i w hq
    obtain ⟨ok', ex', bd'⟩ := ih (fun q hq' => hw q (List.mem_cons_of_mem _ hq'))
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ok
      · exact ok' x hx
    · simp only [List.map_cons, leafExactSum, List.sum_cons, dot] at ex' ⊢
      rw [ex, ex']; ring
    · intro x hx
      simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [ex]
        have hbi := abs_le.mp (hb i)
        rw [abs_le]; constructor <;> nlinarith [hq.1, hq.2]
      · exact bd' x hx

/-- **Exact pre-activations.** A neuron with a nonzero bias, or one that reads no scratch slot, computes in
float64 exactly its ideal pre-activation `(bias2 + 2 dot) / 2` on the integer state. -/
theorem preF_exact {rnd : ℝ → ℝ} (hR : RoundModel rnd) {b : Nat → Int} {h : Nat → ℝ}
    (hb : ∀ i, |b i| ≤ 2 ^ 20) (hin : NearInt rnd b h) {n : Neuron} (hn : n ∈ mazeMLP)
    (hcase : n.bias2 ≠ 0 ∨ ∀ q ∈ n.ins, q.1 < 15 ∨ 34 < q.1) {z : ℝ} (hz : PreF rnd n h z) :
    z = ((n.bias2 + 2 * dot n.ins b : ℤ) : ℝ) / 2 := by
  obtain ⟨S, hS, rfl⟩ := hz
  obtain ⟨hlen, hw⟩ := mlp_ins_small n hn
  obtain ⟨hb1, hb2⟩ := mlp_bias_small n hn
  obtain ⟨ok, exs, bd⟩ := leaves_in hR hb hin n.ins hw
  set l := n.ins.map fun q => rnd ((q.2 : ℝ) * h q.1) with hl
  have hll : l.length ≤ 8 := by rw [hl, List.length_map]; exact hlen
  have habs28 : leafAbsSum ex2 l ≤ 2 ^ 28 := by
    have := leafAbsSum_le ex2 l (2 ^ 25) bd
    have h8 : (l.length : ℤ) ≤ 8 := by exact_mod_cast hll
    nlinarith
  have habs : leafAbsSum ex2 l ≤ 2 ^ 42 := habs28.trans (by norm_num)
  have hQ : |leafExactSum ex2 l| ≤ 2 ^ 28 := (abs_leafExactSum_le ex2 l).trans habs28
  obtain ⟨e₁, t₁⟩ := fsum_exact_or_tiny hR ex2 cMlp_pos cMlp_eta cMlp_small hS ok habs (by omega)
  rw [exs] at e₁ t₁ hQ
  by_cases hQ0 : 2 * dot n.ins b = 0
  · rw [hQ0, add_zero]
    rcases hcase with hbias | hnos
    · -- the bias absorbs the tiny sum
      have hS' := t₁ hQ0
      have hsmall : |S| ≤ ((2 : ℝ) ^ 60)⁻¹ := by
        have hk : (l.length : ℝ) ≤ 8 := by exact_mod_cast hll
        have : cMlp * (2 * (l.length : ℝ) - 1) ≤ cMlp * 16 :=
          mul_le_mul_of_nonneg_left (by linarith) cMlp_pos
        have : cMlp * 16 ≤ ((2 : ℝ) ^ 60)⁻¹ := by unfold cMlp; norm_num
        linarith
      rw [add_comm]
      exact hR.absorb n.bias2 hbias (by rw [abs_le]; constructor <;> omega) S hsmall
    · -- no scratch input: every summand is exact, so the sum is exactly `0`
      have hex : ∀ x ∈ l, x = (ex2 x : ℝ) / 2 := by
        intro x hx
        rw [hl, List.mem_map] at hx
        obtain ⟨⟨i, w⟩, hq, rfl⟩ := hx
        have hi : h i = b i := by
          rcases hin i with he | ⟨h15, h34, -⟩
          · exact he
          · rcases hnos (i, w) hq with h' | h' <;> simp at h' <;> omega
        have hq2 := hw (i, w) hq
        have hk : (w : ℝ) * h i = ((2 * w * b i : ℤ) : ℝ) / 2 := by rw [hi]; push_cast; ring
        have hbi := abs_le.mp (hb i)
        have hqb : |2 * w * b i| ≤ 2 ^ 42 := by rw [abs_le]; constructor <;> nlinarith [hq2.1, hq2.2]
        simp only
        rw [hk, hR.exact_half _ hqb, ex2_half]
      have hS0 := fsum_exact hR ex2 hS hex habs
      rw [exs, hQ0] at hS0
      rw [hS0]
      have := hR.exact_half (n.bias2) (by rw [abs_le]; constructor <;> omega)
      push_cast
      simpa using this
  · have hS' := e₁ hQ0
    rw [hS']
    have hsum : ((2 * dot n.ins b : ℤ) : ℝ) / 2 + (n.bias2 : ℝ) / 2 =
        ((n.bias2 + 2 * dot n.ins b : ℤ) : ℝ) / 2 := by push_cast; ring
    rw [hsum]
    exact hR.exact_half _ (by
      have := abs_le.mp hQ
      rw [abs_le]; constructor <;> omega)

/-- **Clean-up neurons.** A bias-`0` neuron reading one slot `i` with weight `w = ±1` computes exactly
`w * h i` (the slot holds a float). -/
theorem preF_clean {rnd : ℝ → ℝ} (hR : RoundModel rnd) {h : Nat → ℝ} {n : Neuron} {i : Nat} {w : Int}
    (hb0 : n.bias2 = 0) (hins : n.ins = [(i, w)]) (hw : w = 1 ∨ w = -1) (hf : rnd (h i) = h i)
    {z : ℝ} (hz : PreF rnd n h z) : z = (w : ℝ) * h i := by
  obtain ⟨S, hS, rfl⟩ := hz
  rw [hins] at hS
  simp only [List.map_cons, List.map_nil] at hS
  have hleaf : rnd ((w : ℝ) * h i) = (w : ℝ) * h i := by
    rcases hw with rfl | rfl
    · simpa using hf
    · simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      rw [hR.neg, hf]
  have hS1 := fsum_single hR hS (by simp [hR.idem]) (by
    simp only [List.filter_cons, List.filter_nil]; split <;> simp)
  simp only [List.sum_cons, List.sum_nil, add_zero] at hS1
  rw [hS1, hb0]
  simp only [Int.cast_zero, zero_div, add_zero]
  rw [hR.idem, hleaf]

/-! ## Output columns -/

theorem coef_filter (l : List (Nat × Int)) (o : Nat) :
    coef l o = ((l.filter fun q => q.1 = o).map (·.2)).sum := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨j, w⟩ := q
    by_cases hj : j = o <;> simp [coef, hj, ih]

theorem forall₂_zip_mem {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ p ∈ xs.zip ys, p.1 ∈ xs ∧ R p.1 p.2 := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨List.mem_cons_self, hr⟩
    · obtain ⟨h1, h2⟩ := ih p hp
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem forall₂_zip_fst {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : (xs.zip ys).map Prod.fst = xs :=
  List.map_fst_zip (le_of_eq h.length_eq)

theorem dot_bound (l : List (Nat × Int)) (b : Nat → Int) (hb : ∀ i, |b i| ≤ 2 ^ 20)
    (hw : ∀ q ∈ l, -8 ≤ q.2 ∧ q.2 ≤ 8) : |dot l b| ≤ l.length * 2 ^ 23 := by
  induction l with
  | nil => simp [dot]
  | cons q l ih =>
    obtain ⟨i, w⟩ := q
    have hq := hw (i, w) List.mem_cons_self
    have ih' := ih (fun q hq' => hw q (List.mem_cons_of_mem _ hq'))
    have hbi := abs_le.mp (hb i)
    simp only [dot, List.length_cons]
    push_cast
    have : |w * b i| ≤ 2 ^ 23 := by rw [abs_le]; constructor <;> nlinarith [hq.1, hq.2]
    exact (abs_add_le _ _).trans (by linarith)

/-- The ideal doubled pre-activation of a neuron on the integer state `b`. -/
def preZ (n : Neuron) (b : Nat → Int) : Int := n.bias2 + 2 * dot n.ins b

theorem preZ_bound {n : Neuron} (hn : n ∈ mazeMLP) (b : Nat → Int) (hb : ∀ i, |b i| ≤ 2 ^ 20) :
    |preZ n b| ≤ 2 ^ 28 := by
  obtain ⟨hlen, hw⟩ := mlp_ins_small n hn
  obtain ⟨hb1, hb2⟩ := mlp_bias_small n hn
  have hd := abs_le.mp (dot_bound n.ins b hb hw)
  have hl : (n.ins.length : ℤ) ≤ 8 := by exact_mod_cast hlen
  unfold preZ
  rw [abs_le]; constructor <;> nlinarith

/-- On a non-scratch column, every summand is exact and their exact parts add up to the integer MLP. -/
theorem outLeaves_exact {rnd : ℝ → ℝ} (hR : RoundModel rnd) {b : Nat → Int} (hb : ∀ i, |b i| ≤ 2 ^ 20)
    (o : Nat) (nz : List (Neuron × ℝ))
    (hnz : ∀ p ∈ nz, p.1 ∈ mazeMLP ∧ ((∃ q ∈ p.1.outs, q.1 = o) → p.2 = (preZ p.1 b : ℝ) / 2)) :
    (∀ x ∈ outLeaves rnd nz o, x = (ex2 x : ℝ) / 2) ∧
      leafExactSum ex2 (outLeaves rnd nz o) = mlp2 (nz.map Prod.fst) b o ∧
      leafAbsSum ex2 (outLeaves rnd nz o) ≤ nz.length * 2 ^ 28 := by
  induction nz with
  | nil => simp [outLeaves, leafExactSum, leafAbsSum, mlp2]
  | cons p nz ih =>
    obtain ⟨hmem, hz⟩ := hnz p List.mem_cons_self
    obtain ⟨ex, es, ab⟩ := ih (fun p' hp' => hnz p' (List.mem_cons_of_mem _ hp'))
    obtain ⟨hlen1, hw1⟩ := mlp_outs_single p.1 hmem
    have hZ := abs_le.mp (preZ_bound hmem b hb)
    have hloc : ∀ q ∈ p.1.outs.filter (fun q => q.1 = o),
        rnd ((q.2 : ℝ) * max p.2 0) = ((q.2 * max (preZ p.1 b) 0 : ℤ) : ℝ) / 2 ∧
          ex2 (rnd ((q.2 : ℝ) * max p.2 0)) = q.2 * max (preZ p.1 b) 0 := by
      intro q hq
      obtain ⟨hqo, hqo'⟩ := List.mem_filter.mp hq
      have hp2 : p.2 = (preZ p.1 b : ℝ) / 2 := hz ⟨q, hqo, by simpa using hqo'⟩
      have hval : (q.2 : ℝ) * max p.2 0 = ((q.2 * max (preZ p.1 b) 0 : ℤ) : ℝ) / 2 := by
        rw [hp2]; push_cast
        rw [show max ((preZ p.1 b : ℝ) / 2) 0 = max (preZ p.1 b : ℝ) 0 / 2 by
          rcases le_total (preZ p.1 b : ℝ) 0 with h | h
          · rw [max_eq_right h, max_eq_right (by linarith)]; ring
          · rw [max_eq_left h, max_eq_left (by linarith)]]
        ring
      have hbound : |q.2 * max (preZ p.1 b) 0| ≤ 2 ^ 42 := by
        rcases hw1 q hqo with h1 | h1 <;> rw [h1] <;>
          · rw [abs_le]; constructor <;> omega
      rw [hval, hR.exact_half _ hbound, ex2_half]
      exact ⟨rfl, rfl⟩
    simp only [outLeaves, List.flatMap_cons, List.map_cons, List.length_cons] at ex es ab ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        rw [(hloc q hq).2]; exact (hloc q hq).1
      · exact ex x hx
    · rw [leafExactSum_append, es]
      simp only [mlp2]
      congr 1
      rw [coef_filter, leafExactSum, List.map_map, ← List.sum_map_mul_right]
      apply congrArg List.sum
      apply List.map_congr_left
      intro q hq
      simp only [Function.comp, (hloc q hq).2, relu, preZ]
    · rw [leafAbsSum_append]
      have hloc_len : (p.1.outs.filter fun q => q.1 = o).length ≤ 1 :=
        (List.length_filter_le _ _).trans (by omega)
      have h1 := leafAbsSum_le ex2 ((p.1.outs.filter fun q => q.1 = o).map
        fun q => rnd ((q.2 : ℝ) * max p.2 0)) (2 ^ 28) (by
          intro x hx
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          rw [(hloc q hq).2]
          have hq2 := hw1 q (List.mem_filter.mp hq).1
          rcases hq2 with h | h <;> rw [h] <;> rw [abs_le] <;> constructor <;> omega)
      rw [List.length_map] at h1
      have : ((p.1.outs.filter fun q => q.1 = o).length : ℤ) ≤ 1 := by exact_mod_cast hloc_len
      push_cast
      nlinarith

/-- **Non-scratch columns.** The float64 value of output column `o` is exactly the integer MLP's, halved. -/
theorem outF_exact {rnd : ℝ → ℝ} (hR : RoundModel rnd) {b : Nat → Int} {h : Nat → ℝ}
    (hb : ∀ i, |b i| ≤ 2 ^ 20) (hin : NearInt rnd b h) {zs : List ℝ}
    (hzs : List.Forall₂ (fun n z => PreF rnd n h z) mazeMLP zs) (o : Nat) (ho : o < 15 ∨ 34 < o)
    {y : ℝ} (hy : OutF rnd (mazeMLP.zip zs) o y) :
    y = (mlp2 mazeMLP b o : ℝ) / 2 ∧ |mlp2 mazeMLP b o| ≤ 2 ^ 36 := by
  have hnz : ∀ p ∈ mazeMLP.zip zs, p.1 ∈ mazeMLP ∧
      ((∃ q ∈ p.1.outs, q.1 = o) → p.2 = (preZ p.1 b : ℝ) / 2) := by
    intro p hp
    obtain ⟨hmem, hpre⟩ := forall₂_zip_mem hzs p hp
    refine ⟨hmem, fun ⟨q, hq, hqo⟩ => ?_⟩
    have hcase : p.1.bias2 ≠ 0 ∨ ∀ q ∈ p.1.ins, q.1 < 15 ∨ 34 < q.1 := by
      by_cases hb0 : p.1.bias2 = 0
      · right
        intro q' hq'
        by_contra hc
        obtain ⟨-, hout, -⟩ := mlp_scratch_readers p.1 hmem hb0 q' hq' (by omega) (by omega)
        rw [hout] at hq
        simp only [List.mem_singleton] at hq
        rw [hq] at hqo
        simp only at hqo
        omega
      · exact Or.inl hb0
    exact preF_exact hR hb hin hmem hcase hpre
  obtain ⟨ex, es, ab⟩ := outLeaves_exact hR hb o _ hnz
  rw [forall₂_zip_fst hzs] at es
  have hlen : ((mazeMLP.zip zs).length : ℤ) ≤ 86 := by
    rw [List.length_zip, ← hzs.length_eq, min_self]; decide
  have hab : leafAbsSum ex2 (outLeaves rnd (mazeMLP.zip zs) o) ≤ 2 ^ 36 := by nlinarith
  have hm : |mlp2 mazeMLP b o| ≤ 2 ^ 36 := by
    rw [← es]; exact (abs_leafExactSum_le _ _).trans hab
  refine ⟨?_, hm⟩
  rcases hy with ⟨hnil, rfl⟩ | hs
  · rw [← es, hnil]; simp [leafExactSum]
  · rw [fsum_exact hR ex2 hs ex (hab.trans (by norm_num)), es]

/-- If every entry is `0` or `v`, and the entries add up to `v`, at most one entry is nonzero. -/
theorem filter_ne_zero_le_one (l : List ℝ) (v : ℝ) (h : ∀ x ∈ l, x = 0 ∨ x = v) (hs : l.sum = v) :
    (l.filter (· ≠ 0)).length ≤ 1 := by
  have hrep : l.filter (· ≠ 0) = List.replicate (l.filter (· ≠ 0)).length v := by
    rw [List.eq_replicate_iff]
    refine ⟨rfl, fun x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    rcases h x hx1 with h0 | hv
    · simp [h0] at hx2
    · exact hv
  have hsum := sum_filter_ne_zero l
  rw [hrep, List.sum_replicate, hs, nsmul_eq_mul] at hsum
  by_cases hv : v = 0
  · have : l.filter (· ≠ 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rcases h x hx with h0 | h0 <;> simp [h0, hv]
    rw [this]; simp
  · have hk : ((l.filter (· ≠ 0)).length : ℝ) = 1 :=
      mul_right_cancel₀ hv (hsum.trans (one_mul v).symm)
    have : (l.filter (· ≠ 0)).length = 1 := by exact_mod_cast hk
    omega

/-- On a scratch column, every summand is `0` or `-h o`, and their plain sum is the real MLP's. -/
theorem outLeaves_sum_scratch {rnd : ℝ → ℝ} (hR : RoundModel rnd) {h : Nat → ℝ} (o : Nat)
    (hf : rnd (h o) = h o) (nz : List (Neuron × ℝ))
    (hnz : ∀ p ∈ nz, p.1 ∈ mazeMLP ∧ ∀ q ∈ p.1.outs, q.1 = o →
      p.1.bias2 = 0 ∧ p.1.ins = [(o, -q.2)] ∧ (q.2 = 1 ∨ q.2 = -1) ∧ p.2 = ((-q.2 : ℤ) : ℝ) * h o) :
    (∀ x ∈ outLeaves rnd nz o, (x = 0 ∨ x = -h o) ∧ rnd x = x) ∧
      (outLeaves rnd nz o).sum = mlpR (nz.map Prod.fst) h o := by
  induction nz with
  | nil => simp [outLeaves, mlpR]
  | cons p nz ih =>
    obtain ⟨hmem, hz⟩ := hnz p List.mem_cons_self
    obtain ⟨hv, hs⟩ := ih (fun p' hp' => hnz p' (List.mem_cons_of_mem _ hp'))
    have hloc : ∀ q ∈ p.1.outs.filter (fun q => q.1 = o),
        rnd ((q.2 : ℝ) * max p.2 0) = (q.2 : ℝ) * max p.2 0 ∧
          ((q.2 : ℝ) * max p.2 0 = 0 ∨ (q.2 : ℝ) * max p.2 0 = -h o) := by
      intro q hq
      obtain ⟨hqo, hqo'⟩ := List.mem_filter.mp hq
      obtain ⟨-, -, hw, hp2⟩ := hz q hqo (by simpa using hqo')
      rw [hp2]
      rcases hw with hw | hw <;> rw [hw] <;> push_cast
      · rcases le_total (h o) 0 with hl | hl
        · rw [max_eq_left (by linarith)]
          refine ⟨by rw [show (1 : ℝ) * (-1 * h o) = -h o by ring, hR.neg, hf], Or.inr (by ring)⟩
        · rw [max_eq_right (by linarith)]
          refine ⟨by simp [hR.zero], Or.inl (by ring)⟩
      · rcases le_total (h o) 0 with hl | hl
        · rw [max_eq_right (by linarith)]
          refine ⟨by simp [hR.zero], Or.inl (by ring)⟩
        · rw [max_eq_left (by linarith)]
          refine ⟨by rw [show (-1 : ℝ) * (1 * h o) = -h o by ring, hR.neg, hf], Or.inr (by ring)⟩
    simp only [outLeaves, List.flatMap_cons, List.map_cons] at hv hs ⊢
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        rw [(hloc q hq).1]
        exact ⟨(hloc q hq).2, by rw [(hloc q hq).1]⟩
      · exact hv x hx
    · rw [List.sum_append, hs]
      simp only [mlpR]
      congr 1
      have hmap : ((p.1.outs.filter fun q => q.1 = o).map fun q => rnd ((q.2 : ℝ) * max p.2 0)) =
          (p.1.outs.filter fun q => q.1 = o).map fun q => (q.2 : ℝ) * max p.2 0 :=
        List.map_congr_left (fun q hq => (hloc q hq).1)
      rw [hmap, List.sum_map_mul_right, coef_filter]
      push_cast
      by_cases hw : ∃ q ∈ p.1.outs, q.1 = o
      · obtain ⟨q, hq, hqo⟩ := hw
        obtain ⟨hb0, hins, -, hp2⟩ := hz q hq hqo
        rw [hb0, hins, hp2]
        simp only [reluR, dotR, Int.cast_zero, zero_div, zero_add, add_zero]
        simp [List.map_map, Function.comp_def]
      · have : (p.1.outs.filter fun q => q.1 = o) = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq hqo
          exact hw ⟨q, hq, by simpa using hqo⟩
        rw [this]
        simp

theorem tauF_pos : 0 ≤ tauF := by unfold tauF; positivity

theorem tauF_small : tauF ≤ 1 / 128 := by unfold tauF; norm_num

/-- A coordinate of a `NearInt` state is a float. -/
theorem nearInt_float {rnd : ℝ → ℝ} (hR : RoundModel rnd) {b : Nat → Int} {h : Nat → ℝ}
    (hb : ∀ i, |b i| ≤ 2 ^ 20) (hin : NearInt rnd b h) (i : Nat) : rnd (h i) = h i := by
  rcases hin i with he | ⟨-, -, -, -, hf⟩
  · rw [he]
    have hq : |2 * b i| ≤ 2 ^ 42 := by
      have := abs_le.mp (hb i); rw [abs_le]; constructor <;> omega
    have := hR.exact_half (2 * b i) hq
    push_cast at this
    rwa [show (2 : ℝ) * (b i : ℝ) / 2 = b i by ring] at this
  · exact hf

/-- The real-number MLP returns `-h o` on a scratch slot (it erases the slot, `robust_step`). -/
theorem mlpR_scratch {rnd : ℝ → ℝ} {b : Nat → Int} {h : Nat → ℝ} (hin : NearInt rnd b h) (o : Nat)
    (h15 : 15 ≤ o) (h34 : o ≤ 34) : mlpR mazeMLP h o = -h o := by
  have he : ∀ i, |h i - b i| ≤ tauF := by
    intro i
    rcases hin i with he | ⟨-, -, hb0, ht, -⟩
    · rw [he, sub_self, abs_zero]; exact tauF_pos
    · rw [hb0]; simpa using ht
  have hsupp : ∀ i, h i - b i ≠ 0 → 15 ≤ i ∧ i ≤ 34 := by
    intro i hi
    rcases hin i with he | ⟨h1, h2, -⟩
    · exact absurd (by rw [he, sub_self]) hi
    · exact ⟨h1, h2⟩
  have hr := robust_step b (fun i => h i - b i) tauF_pos tauF_small he hsupp o
  have hfun : (fun i => (b i : ℝ) + (h i - b i)) = h := funext fun i => by ring
  rw [hfun, mlp_scratch_cleared b o h15 h34] at hr
  simp only [stepR, Int.cast_zero] at hr
  linarith

/-- **Scratch columns.** The float64 value of scratch column `o` is exactly `-h o`. -/
theorem outF_scratch {rnd : ℝ → ℝ} (hR : RoundModel rnd) {b : Nat → Int} {h : Nat → ℝ}
    (hb : ∀ i, |b i| ≤ 2 ^ 20) (hin : NearInt rnd b h) {zs : List ℝ}
    (hzs : List.Forall₂ (fun n z => PreF rnd n h z) mazeMLP zs) (o : Nat) (h15 : 15 ≤ o) (h34 : o ≤ 34)
    {y : ℝ} (hy : OutF rnd (mazeMLP.zip zs) o y) : y = -h o := by
  have hf := nearInt_float hR hb hin o
  have hnz : ∀ p ∈ mazeMLP.zip zs, p.1 ∈ mazeMLP ∧ ∀ q ∈ p.1.outs, q.1 = o →
      p.1.bias2 = 0 ∧ p.1.ins = [(o, -q.2)] ∧ (q.2 = 1 ∨ q.2 = -1) ∧ p.2 = ((-q.2 : ℤ) : ℝ) * h o := by
    intro p hp
    obtain ⟨hmem, hpre⟩ := forall₂_zip_mem hzs p hp
    refine ⟨hmem, fun q hq hqo => ?_⟩
    obtain ⟨hb0, hins⟩ := mlp_scratch_writers p.1 hmem q hq (by omega) (by omega)
    rw [hqo] at hins
    have hw := (mlp_outs_single p.1 hmem).2 q hq
    refine ⟨hb0, hins, hw, ?_⟩
    exact preF_clean hR hb0 hins (by rcases hw with h | h <;> rw [h] <;> simp) hf hpre
  obtain ⟨hv, hs⟩ := outLeaves_sum_scratch hR o hf _ hnz
  rw [forall₂_zip_fst hzs, mlpR_scratch hin o h15 h34] at hs
  rcases hy with ⟨hnil, rfl⟩ | hsum
  · rw [hnil, List.sum_nil] at hs; linarith
  · rw [fsum_single hR hsum (fun x hx => (hv x hx).2)
      (filter_ne_zero_le_one _ _ (fun x hx => (hv x hx).1) hs), hs]

/-! ## The whole MLP -/

/-- **Float64 MLP.** On an input that is the integer state `b` except for tiny floats in scratch slots whose
ideal value is `0`, the float64 MLP update returns exactly the ideal next state, in every coordinate. -/
theorem float_mlp_step {rnd : ℝ → ℝ} (hR : RoundModel rnd) {b : Nat → Int} {h h' : Nat → ℝ}
    (hb : ∀ i, |b i| ≤ 2 ^ 20) (hin : NearInt rnd b h) (hm : MlpF rnd h h') (o : Nat) :
    h' o = (step2 mazeMLP b o : ℝ) / 2 := by
  obtain ⟨zs, hzs, hout⟩ := hm
  obtain ⟨y, hy, hh⟩ := hout o
  rw [hh]
  by_cases hs : 15 ≤ o ∧ o ≤ 34
  · rw [outF_scratch hR hb hin hzs o hs.1 hs.2 hy, add_neg_cancel, hR.zero, add_zero, hR.zero,
      mlp_scratch_cleared b o hs.1 hs.2]
    simp
  · have ho : o < 15 ∨ 34 < o := by omega
    obtain ⟨hy', hm⟩ := outF_exact hR hb hin hzs o ho hy
    have hho : h o = b o := by
      rcases hin o with he | ⟨h1, h2, -⟩
      · exact he
      · omega
    rw [hy', hho]
    have hsum : (b o : ℝ) + (mlp2 mazeMLP b o : ℝ) / 2 = ((step2 mazeMLP b o : ℤ) : ℝ) / 2 := by
      simp only [step2]; push_cast; ring
    have hq : |step2 mazeMLP b o| ≤ 2 ^ 42 := by
      have := abs_le.mp hm
      have := abs_le.mp (hb o)
      simp only [step2]
      rw [abs_le]; constructor <;> omega
    rw [hsum, hR.exact_half _ hq, add_zero, hR.exact_half _ hq]

end VerifiedLoopedWSP
