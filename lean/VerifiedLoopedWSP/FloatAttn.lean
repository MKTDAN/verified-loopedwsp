import VerifiedLoopedWSP.FloatMLP
import VerifiedLoopedWSP.RealGrid

/-!
# Float64, part 3: softmax attention in floating point

`AttnF` is the attention half of one loop as the upstream runner computes it for one query cell `v`:

* values `V = H W_v` and the output projection `· W_o` are sparse products, each product rounded and summed in any
  order (`FCol`);
* each head's scores come from the runner's score computation, which is left abstract (`scoreSem`);
* softmax subtracts the row maximum, applies `exp` (`fexp`), sums the row in any order, and divides, each step
  rounded (`SoftmaxF`);
* the weighted sum of values is summed in any order;
* the residual addition is rounded.

Two facts are taken as hypotheses, stated where they are used:

* `ExpModel`: `fexp 0 = 1`, `0 ≤ fexp x ≤ 2^-130` for `x ≤ -98`, and `fexp` returns floats. Any reasonable
  `exp` satisfies this (`e^-98 < 2^-141`).
* `ScoreBound`: the runner's scores are within `1/2` of the exact scores `100 · score`. `python/score_roundoff.py`
  bounds this error by `1e-7` for every pair of cells through side 128, under a binary64 model that allows any
  summation order and fused multiply-add.

`float_attn_step`: on an exact integer state, the float64 attention output in every coordinate is the ideal
post-attention value, except that a scratch slot whose copied bit is `0` may hold a tiny float (at most `2^-115`).
That is exactly the input `float_mlp_step` needs.
-/

namespace VerifiedLoopedWSP

open Real Finset

/-! ## Sparse products in floating point -/

/-- Float value `y` of column `o` of `x M` for a sparse matrix `M` of `(input, output, value)` triples. -/
def FCol (rnd : ℝ → ℝ) (M : List (Nat × Nat × Int)) (x : Nat → ℝ) (o : Nat) (y : ℝ) : Prop :=
  ((M.filter fun t => t.2.1 = o) = [] ∧ y = 0) ∨
    FSum rnd ((M.filter fun t => t.2.1 = o).map fun t => rnd ((t.2.2 : ℝ) * x t.1)) y

theorem FSum.not_nil {rnd : ℝ → ℝ} {s : ℝ} : ¬ FSum rnd [] s := fun h => by
  have := h.length_pos; simp at this

theorem fsum_float {rnd : ℝ → ℝ} (hR : RoundModel rnd) {l : List ℝ} {s : ℝ} (h : FSum rnd l s) :
    (∀ x ∈ l, rnd x = x) → rnd s = s := by
  induction h with
  | leaf x => intro hl; exact hl x List.mem_cons_self
  | node _ _ _ _ => intro _; exact hR.idem _
  | perm hp _ ih => intro hl; exact ih (fun x hx => hl x (hp.mem_iff.mp hx))

theorem matCol_filter (M : List (Nat × Nat × Int)) (a : Nat → Int) (o : Nat) :
    matCol M a o = ((M.filter fun t => t.2.1 = o).map fun t => t.2.2 * a t.1).sum := by
  induction M with
  | nil => rfl
  | cons t M ih =>
    obtain ⟨i, o', w⟩ := t
    by_cases ho : o' = o <;> simp [matCol, ho, ih]

/-- A sparse product with small integer weights, applied to a bounded integer state, is exact in floating point. -/
theorem fcol_exact {rnd : ℝ → ℝ} (hR : RoundModel rnd) (M : List (Nat × Nat × Int)) (a : Nat → Int)
    (hw : ∀ t ∈ M, -8 ≤ t.2.2 ∧ t.2.2 ≤ 8) (ha : ∀ i, |a i| ≤ 2 ^ 20) (hlen : M.length ≤ 2 ^ 10)
    {o : Nat} {y : ℝ} (h : FCol rnd M (fun i => (a i : ℝ)) o y) : y = matCol M a o := by
  set F := M.filter fun t => t.2.1 = o with hF
  have hleaf : ∀ t ∈ F, rnd ((t.2.2 : ℝ) * a t.1) = ((2 * (t.2.2 * a t.1) : ℤ) : ℝ) / 2 ∧
      ex2 (rnd ((t.2.2 : ℝ) * a t.1)) = 2 * (t.2.2 * a t.1) := by
    intro t ht
    have hwt := hw t (List.mem_filter.mp ht).1
    have hai := abs_le.mp (ha t.1)
    have hq : |2 * (t.2.2 * a t.1)| ≤ 2 ^ 42 := by
      rw [abs_le]; constructor <;> nlinarith [hwt.1, hwt.2]
    have hval : (t.2.2 : ℝ) * a t.1 = ((2 * (t.2.2 * a t.1) : ℤ) : ℝ) / 2 := by push_cast; ring
    rw [hval, hR.exact_half _ hq, ex2_half]
    exact ⟨rfl, rfl⟩
  set L := F.map fun t => rnd ((t.2.2 : ℝ) * a t.1) with hL
  have hex : ∀ x ∈ L, x = (ex2 x : ℝ) / 2 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    rw [(hleaf t ht).2]; exact (hleaf t ht).1
  have hsum : leafExactSum ex2 L = 2 * matCol M a o := by
    rw [matCol_filter, leafExactSum, hL, List.map_map, Function.comp_def, ← hF,
      List.map_congr_left (fun t ht => (hleaf t ht).2), List.sum_map_mul_left]
  have hFlen : F.length ≤ 2 ^ 10 := (List.length_filter_le _ _).trans hlen
  have habs : leafAbsSum ex2 L ≤ 2 ^ 42 := by
    have := leafAbsSum_le ex2 L (2 ^ 25) (by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      rw [(hleaf t ht).2]
      have hwt := hw t (List.mem_filter.mp ht).1
      have hai := abs_le.mp (ha t.1)
      rw [abs_le]; constructor <;> nlinarith [hwt.1, hwt.2])
    rw [hL, List.length_map] at this
    have : (F.length : ℤ) ≤ 2 ^ 10 := by exact_mod_cast hFlen
    nlinarith
  rcases h with ⟨hnil, rfl⟩ | hs
  · rw [matCol_filter, hnil]; simp
  · rw [fsum_exact hR ex2 hs hex habs, hsum]; push_cast; ring

/-! ## Softmax -/

/-- Facts about the runner's `exp` used by the proof. -/
structure ExpModel (rnd fexp : ℝ → ℝ) : Prop where
  zero : fexp 0 = 1
  small : ∀ x : ℝ, x ≤ -98 → 0 ≤ fexp x ∧ fexp x ≤ ((2 : ℝ) ^ 130)⁻¹
  float : ∀ x : ℝ, rnd (fexp x) = fexp x

section Softmax

variable {V : Type*} [Fintype V] [Nonempty V]

/-- The row maximum. -/
noncomputable def smax (s : V → ℝ) : ℝ := univ.sup' univ_nonempty s

/-- Float softmax of the row `s`, max-shifted as in the upstream runner. -/
def SoftmaxF (rnd fexp : ℝ → ℝ) (s P : V → ℝ) : Prop :=
  ∃ den, FSum rnd (univ.toList.map fun j => fexp (rnd (s j - smax s))) den ∧
    ∀ j, P j = rnd (fexp (rnd (s j - smax s)) / den)

/-- The tiny bound for softmax weights, `2^-130`. -/
noncomputable def cSm : ℝ := ((2 : ℝ) ^ 130)⁻¹

theorem cSm_pos : 0 ≤ cSm := by unfold cSm; positivity

theorem cSm_eta : etaRound ≤ cSm / 2 := by
  have := etaRound_le
  unfold cSm
  have : ((2 : ℝ) ^ 200)⁻¹ ≤ ((2 : ℝ) ^ 130)⁻¹ / 2 := by norm_num
  linarith

theorem cSm_small : cSm * 2 ^ 51 ≤ ((2 : ℝ) ^ 60)⁻¹ := by unfold cSm; norm_num

theorem ex2_one : ex2 1 = 2 := by
  have := ex2_half 2
  simpa using this

/-- **Float softmax is one-hot at a clear winner.** If `w` beats every other key by at least `99`, the float64
softmax gives `w` weight exactly `1` and every other key a float weight in `[0, 2^-130]`. -/
theorem softmaxF_onehot {rnd fexp : ℝ → ℝ} (hR : RoundModel rnd) (hE : ExpModel rnd fexp) [DecidableEq V]
    (s : V → ℝ) (w : V) (hgap : ∀ j, j ≠ w → s j + 99 ≤ s w) (hbig : ∀ j, |s j| ≤ 2 ^ 40)
    (hcard : Fintype.card V ≤ 2 ^ 20) {P : V → ℝ} (hP : SoftmaxF rnd fexp s P) :
    P w = 1 ∧ ∀ j, j ≠ w → 0 ≤ P j ∧ P j ≤ cSm ∧ rnd (P j) = P j := by
  obtain ⟨den, hden, hPj⟩ := hP
  have hmax : smax s = s w := by
    apply le_antisymm
    · apply sup'_le
      intro j _
      by_cases hj : j = w
      · rw [hj]
      · linarith [hgap j hj]
    · exact le_sup' s (mem_univ w)
  set E : V → ℝ := fun j => fexp (rnd (s j - smax s)) with hE'
  have hEw : E w = 1 := by simp only [hE', hmax, sub_self, hR.zero, hE.zero]
  have hEj : ∀ j, j ≠ w → 0 ≤ E j ∧ E j ≤ cSm := by
    intro j hj
    have hx : s j - s w ≤ -99 := by linarith [hgap j hj]
    have hxb : |s j - s w| ≤ 2 ^ 100 := by
      have := abs_sub (s j) (s w)
      have := hbig j
      have := hbig w
      have : (2 : ℝ) ^ 40 + 2 ^ 40 ≤ 2 ^ 100 := by norm_num
      linarith
    have hr := abs_le.mp (hR.rel _ hxb)
    have habs : |s j - s w| = -(s j - s w) := abs_of_neg (by linarith)
    have he := etaRound_le
    have hrnd : rnd (s j - s w) ≤ -98 := by
      have : ((2 : ℝ) ^ 53)⁻¹ * |s j - s w| ≤ ((2 : ℝ) ^ 53)⁻¹ * 2 ^ 100 :=
        mul_le_mul_of_nonneg_left hxb (by positivity)
      rw [habs] at hr this
      have h1 : rnd (s j - s w) ≤ (s j - s w) + ((2 : ℝ) ^ 53)⁻¹ * -(s j - s w) + etaRound := by linarith
      have h2 : (s j - s w) + ((2 : ℝ) ^ 53)⁻¹ * -(s j - s w) = (s j - s w) * (1 - ((2 : ℝ) ^ 53)⁻¹) := by
        ring
      have h3 : (s j - s w) * (1 - ((2 : ℝ) ^ 53)⁻¹) ≤ -99 * (1 - ((2 : ℝ) ^ 53)⁻¹) :=
        mul_le_mul_of_nonneg_right hx (by norm_num)
      have h4 : -99 * (1 - ((2 : ℝ) ^ 53)⁻¹) + ((2 : ℝ) ^ 200)⁻¹ ≤ -98 := by norm_num
      linarith
    simp only [hE', hmax]
    exact hE.small _ hrnd
  -- the denominator is exactly 1
  have hden1 : den = 1 := by
    apply fsum_eq_one hR ex2 cSm_pos cSm_eta cSm_small hden
    · intro x hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      by_cases hj : j = w
      · rw [hj]; left; show E w = _; rw [hEw, ex2_one]; norm_num
      · right
        obtain ⟨h0, h1⟩ := hEj j hj
        have : ex2 (E j) = 0 := ex2_tiny (by
          rw [abs_of_nonneg h0]; exact h1.trans (by unfold cSm; norm_num))
        exact ⟨this, by rw [abs_of_nonneg h0]; exact h1⟩
    · have : leafAbsSum ex2 (univ.toList.map E) = 2 := by
        rw [leafAbsSum, List.map_map, Finset.sum_map_toList,
          Finset.sum_eq_single w (fun j _ hj => ?_) (fun h => absurd (mem_univ w) h)]
        · simp only [Function.comp, hEw, ex2_one]; rfl
        · obtain ⟨h0, h1⟩ := hEj j hj
          simp only [Function.comp]
          rw [ex2_tiny (by rw [abs_of_nonneg h0]; exact h1.trans (by unfold cSm; norm_num))]
          rfl
      rw [this]; norm_num
    · rw [List.length_map, Finset.length_toList, card_univ]; exact hcard.trans (by norm_num)
    · rw [leafExactSum, List.map_map, Finset.sum_map_toList,
        Finset.sum_eq_single w (fun j _ hj => ?_) (fun h => absurd (mem_univ w) h)]
      · simp only [Function.comp, hEw, ex2_one]
      · obtain ⟨h0, h1⟩ := hEj j hj
        simp only [Function.comp]
        exact ex2_tiny (by rw [abs_of_nonneg h0]; exact h1.trans (by unfold cSm; norm_num))
  have hPE : ∀ j, P j = E j := by
    intro j
    rw [hPj j, hden1, div_one]
    exact hE.float _
  refine ⟨by rw [hPE, hEw], fun j hj => ?_⟩
  rw [hPE]
  exact ⟨(hEj j hj).1, (hEj j hj).2, hE.float _⟩

omit [Nonempty V] in
/-- **Float attention value.** With one-hot float weights, the float weighted sum of a 0/1 value column is the
winner's value exactly when it is `1`, and a tiny float (at most `2^-115`) when it is `0`. -/
theorem attnValF {rnd : ℝ → ℝ} (hR : RoundModel rnd) [DecidableEq V] {P : V → ℝ} (w : V) (hPw : P w = 1)
    (hPj : ∀ j, j ≠ w → 0 ≤ P j ∧ P j ≤ cSm ∧ rnd (P j) = P j) (val : V → ℤ)
    (hval : ∀ j, val j = 0 ∨ val j = 1) (hcard : Fintype.card V ≤ 16384) {A : ℝ}
    (hA : FSum rnd (univ.toList.map fun j => rnd (P j * val j)) A) :
    (val w = 1 → A = 1) ∧ (val w = 0 → |A| ≤ tauF ∧ rnd A = A) := by
  set L : V → ℝ := fun j => rnd (P j * val j) with hL
  have hLw : L w = val w := by
    simp only [hL, hPw, one_mul]
    rcases hval w with h | h <;> rw [h] <;> simp [hR.zero]
    have := hR.exact_half 2 (by norm_num); simpa using this
  have hLj : ∀ j, j ≠ w → 0 ≤ L j ∧ L j ≤ cSm ∧ rnd (L j) = L j := by
    intro j hj
    obtain ⟨h0, h1, hf⟩ := hPj j hj
    simp only [hL]
    rcases hval j with h | h <;> rw [h] <;> simp [hR.zero, hf, h0, h1, cSm_pos]
  have hexw : ex2 (L w) = 2 * val w := by
    rw [hLw]
    have := ex2_half (2 * val w)
    push_cast at this
    rwa [show (2 : ℝ) * (val w : ℝ) / 2 = val w by ring] at this
  have hexj : ∀ j, j ≠ w → ex2 (L j) = 0 := fun j hj => ex2_tiny (by
    rw [abs_of_nonneg (hLj j hj).1]; exact (hLj j hj).2.1.trans (by unfold cSm; norm_num))
  have hok : ∀ x ∈ univ.toList.map L, LeafOK ex2 cSm x := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    by_cases hj : j = w
    · rw [hj]; left; rw [hexw, hLw]; push_cast; ring
    · right; exact ⟨hexj j hj, by rw [abs_of_nonneg (hLj j hj).1]; exact (hLj j hj).2.1⟩
  have hsum : leafExactSum ex2 (univ.toList.map L) = 2 * val w := by
    rw [leafExactSum, List.map_map, Finset.sum_map_toList, Function.comp_def,
      Finset.sum_eq_single w (fun j _ hj => hexj j hj) (fun h => absurd (mem_univ w) h)]
    exact hexw
  have habs : leafAbsSum ex2 (univ.toList.map L) ≤ 2 ^ 42 := by
    rw [leafAbsSum, List.map_map, Finset.sum_map_toList, Function.comp_def,
      Finset.sum_eq_single w (fun j _ hj => by simp [hexj j hj]) (fun h => absurd (mem_univ w) h)]
    simp only [hexw]
    rcases hval w with h | h <;> rw [h] <;> norm_num
  have hlen : (univ.toList.map L).length ≤ 2 ^ 50 := by
    rw [List.length_map, Finset.length_toList, card_univ]; exact hcard.trans (by norm_num)
  obtain ⟨e₁, t₁⟩ := fsum_exact_or_tiny hR ex2 cSm_pos cSm_eta cSm_small hA hok habs hlen
  rw [hsum] at e₁ t₁
  refine ⟨fun h1 => ?_, fun h0 => ?_⟩
  · rw [e₁ (by rw [h1]; decide), h1]; norm_num
  · have hb := t₁ (by rw [h0]; rfl)
    rw [List.length_map, Finset.length_toList, card_univ] at hb
    refine ⟨?_, fsum_float hR hA (fun x hx => ?_)⟩
    · have hc : (Fintype.card V : ℝ) ≤ 16384 := by exact_mod_cast hcard
      have : cSm * (2 * (Fintype.card V : ℝ) - 1) ≤ cSm * 32768 :=
        mul_le_mul_of_nonneg_left (by linarith) cSm_pos
      have : cSm * 32768 = tauF := by unfold cSm tauF; norm_num
      linarith
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      exact hR.idem _

end Softmax

/-! ## Routing of the published attention weights (checked by `decide`) -/

/-- The value dimension that feeds scratch slot `o`: head `(o - 15) / 5`, position `(o - 15) % 5`. -/
def dimOf (o : Nat) : Nat := 8 * ((o - 15) / 5) + (o - 15) % 5

theorem scratch_cases (o : Nat) (h1 : 15 ≤ o) (h2 : o ≤ 34) :
    o = 15 ∨ o = 16 ∨ o = 17 ∨ o = 18 ∨ o = 19 ∨ o = 20 ∨ o = 21 ∨ o = 22 ∨ o = 23 ∨ o = 24 ∨
      o = 25 ∨ o = 26 ∨ o = 27 ∨ o = 28 ∨ o = 29 ∨ o = 30 ∨ o = 31 ∨ o = 32 ∨ o = 33 ∨ o = 34 := by omega

theorem wo_route (o : Nat) (h1 : 15 ≤ o) (h2 : o ≤ 34) :
    (mazeWo.filter fun t => t.2.1 = o) = [(dimOf o, o, 1)] := by
  rcases scratch_cases o h1 h2 with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

theorem wo_none (o : Nat) (h : o < 15 ∨ 34 < o) : (mazeWo.filter fun t => t.2.1 = o) = [] := by
  rw [List.filter_eq_nil_iff]
  intro t ht
  have := mazeWo_outs t ht
  simp only [decide_eq_true_eq]
  omega

theorem wv_route (o : Nat) (h1 : 15 ≤ o) (h2 : o ≤ 34) (a : Nat → Int) :
    matCol mazeWv a (dimOf o) = a (srcCoord o) := by
  rcases scratch_cases o h1 h2 with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp [matCol, mazeWv, dimOf, srcCoord]

theorem dimOf_head (o : Nat) (h1 : 15 ≤ o) (h2 : o ≤ 34) : dimOf o / 8 = (o - 15) / 5 ∧ dimOf o < 32 := by
  unfold dimOf; omega

theorem wv_small : ∀ t ∈ mazeWv, -8 ≤ t.2.2 ∧ t.2.2 ≤ 8 := by decide

theorem wv_len : mazeWv.length ≤ 2 ^ 10 := by decide

/-! ## Attention on the grid -/

section Grid

variable (n : Nat)

/-- **Score assumption.** `scoreSem H k v j s` says the runner's score computation can return `s` for head `k`,
query cell `v` and key cell `j` on the float state `H`. The assumption: on any state whose position coordinates
are exact, every such `s` is within `1/2` of the exact score `100 · score`. -/
def ScoreBound (scoreSem : ((Fin n × Fin n) → Nat → ℝ) → Nat → Fin n × Fin n → Fin n × Fin n → ℝ → Prop) :
    Prop :=
  ∀ S : Fin n × Fin n → Nat → Int,
    (∀ v, S v 0 = 1 ∧ S v 1 = rowG n v ∧ S v 2 = colG n v ∧
      S v 3 = rowG n v * rowG n v + colG n v * colG n v) →
    ∀ k, k < 4 → ∀ v j s, scoreSem (fun x i => (S x i : ℝ)) k v j s →
      |s - 100 * (score (rowG n v + dr k) (colG n v + dc k) (rowG n j) (colG n j) : ℝ)| ≤ 1 / 2

/-- The attention half of one loop, in float64, for query cell `v`: `h1 = H v + (concat_k P_k V) W_o`. -/
def AttnF [Nonempty (Fin n × Fin n)] (rnd fexp : ℝ → ℝ)
    (scoreSem : ((Fin n × Fin n) → Nat → ℝ) → Nat → Fin n × Fin n → Fin n × Fin n → ℝ → Prop)
    (H : Fin n × Fin n → Nat → ℝ) (v : Fin n × Fin n) (h1 : Nat → ℝ) : Prop :=
  ∃ (Vv : Fin n × Fin n → Nat → ℝ) (sF : Nat → Fin n × Fin n → ℝ) (P : Nat → Fin n × Fin n → ℝ) (A : Nat → ℝ),
    (∀ j dim, dim < 32 → FCol rnd mazeWv (H j) dim (Vv j dim)) ∧
    (∀ k, k < 4 → ∀ j, scoreSem H k v j (sF k j)) ∧
    (∀ k, k < 4 → SoftmaxF rnd fexp (sF k) (P k)) ∧
    (∀ dim, dim < 32 → FSum rnd (univ.toList.map fun j => rnd (P (dim / 8) j * Vv j dim)) (A dim)) ∧
    ∀ o, ∃ y, FCol rnd mazeWo A o y ∧ h1 o = rnd (H v o + y)

theorem score_bound (k : Nat) (hk : k < 4) (hn : n ≤ 128) (v j : Fin n × Fin n) :
    |(score (rowG n v + dr k) (colG n v + dc k) (rowG n j) (colG n j) : ℝ)| ≤ 2 ^ 17 := by
  have hv1 := rowG_bounds n v
  have hv2 := colG_bounds n v
  have hj1 := rowG_bounds n j
  have hj2 := colG_bounds n j
  have hdr : -1 ≤ dr k ∧ dr k ≤ 1 := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp [dr]
  have hdc : -1 ≤ dc k ∧ dc k ≤ 1 := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp [dc]
  have hn' : (n : ℤ) ≤ 128 := by exact_mod_cast hn
  have : |score (rowG n v + dr k) (colG n v + dc k) (rowG n j) (colG n j)| ≤ 2 ^ 17 := by
    unfold score
    rw [abs_le]; constructor <;> nlinarith
  exact_mod_cast this

/-- **Float attention.** On an exact integer state with exact positions, 0/1 copied coordinates and empty
scratch, the float64 attention output for cell `v` is the ideal post-attention state, except that a scratch slot
whose copied bit is `0` may hold a tiny float. -/
theorem float_attn_step [Nonempty (Fin n × Fin n)] {rnd fexp : ℝ → ℝ} (hR : RoundModel rnd)
    (hE : ExpModel rnd fexp)
    {scoreSem : ((Fin n × Fin n) → Nat → ℝ) → Nat → Fin n × Fin n → Fin n × Fin n → ℝ → Prop}
    (hS : ScoreBound n scoreSem) (hn : n ≤ 128) (S : Fin n × Fin n → Nat → Int)
    (hpos : ∀ v, S v 0 = 1 ∧ S v 1 = rowG n v ∧ S v 2 = colG n v ∧
      S v 3 = rowG n v * rowG n v + colG n v * colG n v)
    (hsrc : ∀ j i, 15 ≤ i → i ≤ 34 → S j (srcCoord i) = 0 ∨ S j (srcCoord i) = 1)
    (hscr : ∀ j i, 15 ≤ i → i ≤ 34 → S j i = 0) (hSb : ∀ j i, |S j i| ≤ 2 ^ 20)
    (v : Fin n × Fin n) {h1 : Nat → ℝ} (ha : AttnF n rnd fexp scoreSem (fun x i => (S x i : ℝ)) v h1) :
    NearInt rnd (fun o => S v o + if 15 ≤ o ∧ o ≤ 34 then S (gridNb n ((o - 15) / 5) v) (srcCoord o) else 0)
      h1 := by
  obtain ⟨Vv, sF, P, A, hV, hsc, hsm, hA, hout⟩ := ha
  have hcard : Fintype.card (Fin n × Fin n) ≤ 16384 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul hn hn
    omega
  intro o
  obtain ⟨y, hy, hh⟩ := hout o
  by_cases hs : 15 ≤ o ∧ o ≤ 34
  · obtain ⟨hd8, hd32⟩ := dimOf_head o hs.1 hs.2
    set k := (o - 15) / 5 with hkdef
    have hk : k < 4 := by omega
    set w := gridNb n k v with hw
    set d := dimOf o with hd
    -- values: the copied coordinate, exactly
    have hVv : ∀ j, Vv j d = S j (srcCoord o) := by
      intro j
      rw [fcol_exact hR mazeWv (S j) wv_small (hSb j) wv_len (hV j d hd32), wv_route o hs.1 hs.2]
    -- scores: the intended neighbour wins by at least 99
    have hgap : ∀ j, j ≠ w → sF k j + 99 ≤ sF k w := by
      intro j hj
      have hj' := abs_le.mp (hS S hpos k hk v j (sF k j) (hsc k hk j))
      have hw' := abs_le.mp (hS S hpos k hk v w (sF k w) (hsc k hk w))
      obtain ⟨hw1, hw2⟩ := gridNb_pos n k hk v
      rw [← hw] at hw1 hw2
      have hne : ¬ (rowG n j = clampI n (rowG n v + dr k) ∧ colG n j = clampI n (colG n v + dc k)) := by
        rintro ⟨h1, h2⟩
        apply hj
        rw [← hw1] at h1
        rw [← hw2] at h2
        simp only [rowG, colG] at h1 h2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have gap := attention_gap n (rowG n v) (colG n v) (rowG n j) (colG n j) k hk
        (rowG_bounds n v) (colG_bounds n v) (rowG_bounds n j) (colG_bounds n j) hne
      rw [← hw1, ← hw2] at gap
      have gap' : (score (rowG n v + dr k) (colG n v + dc k) (rowG n j) (colG n j) : ℝ) + 1 ≤
          (score (rowG n v + dr k) (colG n v + dc k) (rowG n w) (colG n w) : ℝ) := by
        exact_mod_cast gap
      linarith
    have hbig : ∀ j, |sF k j| ≤ 2 ^ 40 := by
      intro j
      have h1 := abs_le.mp (hS S hpos k hk v j (sF k j) (hsc k hk j))
      have h2 := abs_le.mp (score_bound n k hk hn v j)
      rw [abs_le]; constructor <;> nlinarith
    obtain ⟨hPw, hPj⟩ := softmaxF_onehot hR hE (sF k) w hgap hbig (hcard.trans (by norm_num)) (hsm k hk)
    have hAd := hA d hd32
    rw [hd8] at hAd
    have hfun : (fun j => rnd (P k j * Vv j d)) = fun j => rnd (P k j * ((S j (srcCoord o) : ℤ) : ℝ)) := by
      funext j; rw [hVv j]
    rw [hfun] at hAd
    obtain ⟨hA1, hA0⟩ := attnValF hR w hPw hPj (fun j => S j (srcCoord o))
      (fun j => hsrc j o hs.1 hs.2) hcard hAd
    -- output projection: slot `o` copies `A d`
    have hAf : rnd (A d) = A d := by
      rcases hsrc w o hs.1 hs.2 with h0 | h1'
      · exact (hA0 h0).2
      · rw [hA1 h1']; have := hR.exact_half 2 (by norm_num); simpa using this
    have hy' : y = A d := by
      rcases hy with ⟨hnil, -⟩ | hsum
      · rw [wo_route o hs.1 hs.2] at hnil; simp at hnil
      · rw [wo_route o hs.1 hs.2] at hsum
        simp only [List.map_cons, List.map_nil, Int.cast_one, one_mul] at hsum
        rw [fsum_single hR hsum (by simp [hR.idem]) (by simp only [List.filter_cons, List.filter_nil]; split <;> simp)]
        simp only [List.sum_cons, List.sum_nil, add_zero]
        rw [← hd, hAf]
    rw [hh, hy']
    beta_reduce
    rw [hscr v o hs.1 hs.2, ite_eq_left hs]
    simp only [Int.cast_zero, zero_add]
    rw [hAf]
    rcases hsrc w o hs.1 hs.2 with h0 | h1'
    · right
      obtain ⟨hab, hfl⟩ := hA0 h0
      exact ⟨hs.1, hs.2, h0, hab, hfl⟩
    · left
      rw [hA1 h1', show S (gridNb n ((o - 15) / 5) v) (srcCoord o) = 1 from h1']
      simp
  · have ho : o < 15 ∨ 34 < o := by omega
    have hy0 : y = 0 := by
      rcases hy with ⟨-, h0⟩ | hsum
      · exact h0
      · rw [wo_none o ho] at hsum; exact absurd hsum FSum.not_nil
    left
    rw [hh, hy0, add_zero]
    have hq : |2 * S v o| ≤ 2 ^ 42 := by
      have := abs_le.mp (hSb v o); rw [abs_le]; constructor <;> omega
    have := hR.exact_half (2 * S v o) hq
    push_cast at this
    rw [show (2 : ℝ) * (S v o : ℝ) / 2 = S v o by ring] at this
    rw [this]
    simp [hs]

end Grid

end VerifiedLoopedWSP
