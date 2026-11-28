import VerifiedLoopedWSP.RealNet

/-!
# The real network on the `n × n` grid equals the ideal run, exactly

`real_run_eq_ideal`: on an `n × n` maze with `n² ≤ 2^90` and a reachable start, the published block over the
reals produces exactly the integer state `idealState t` after every loop `t`, in every coordinate. The block uses
softmax attention over all `n²` cells, with no masking. `idealState t` is labels, pointers and path from
`Path.lean`, plus position and cell type.
-/

namespace VerifiedLoopedWSP

open Real Finset

universe u

/-! ## 0/1 invariants of the ideal run -/

section Bits

variable {W : Type u} (wall : W → Int) (nb : Nat → W → W) (g : W) (m0 : W → Nat → Int)

theorem mSeq_bin (h0 : Encodes wall nb g 0 m0) (t : Nat) (x : W) (j : Nat) (hj : j < 3) :
    0 ≤ mSeq wall nb m0 t x j ∧ mSeq wall nb m0 t x j ≤ 1 := by
  have hm := mSeq_encodes wall nb g m0 h0 t
  by_cases hl : Label (NbAdj nb) (Open wall) g t x j
  · rw [(hm x j hj).1 hl]; omega
  · rw [(hm x j hj).2 hl]; omega

theorem pSeq_bin (hsym : NbSymm nb) (h0 : Encodes wall nb g 0 m0) (t : Nat) (x : W) (k : Nat)
    (hk : k < 4) : 0 ≤ pSeq wall nb m0 t x k ∧ pSeq wall nb m0 t x k ≤ 1 := by
  classical
  cases t with
  | zero => simp [pSeq]
  | succ t =>
    have hm := mSeq_encodes wall nb g m0 h0 t
    simp only [pSeq]
    by_cases hv : Visited (NbAdj nb) (Open wall) g t x
    · obtain ⟨s, hs, hf⟩ := exists_first _ _ g t x hv
      rw [ptr_correct wall nb g hsym hm hf hs hk]
      split <;> omega
    · have hz : ∀ i, i < 3 → mSeq wall nb m0 t x i = 0 :=
        fun i hi => (hm x i hi).2 (fun hl => hv (label_visited _ _ g hl))
      simp [ptrStep, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)]

variable [DecidableEq W]

/-- The embedding's labels: only the goal, with label `0`. -/
def initM (x : W) (i : Nat) : Int := if x = g ∧ i = 0 then 1 else 0

theorem init_encodes (hg : wall g = 0) : Encodes wall nb g 0 (initM g) := by
  intro v i hi
  have key : Label (NbAdj nb) (Open wall) g 0 v i ↔ v = g ∧ i = 0 := by
    constructor
    · rintro ⟨s, hs, hf, hsi⟩
      have : s = 0 := by omega
      subst this
      exact ⟨hf.1.1, by omega⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, Nat.le_refl 0, ⟨⟨rfl, hg⟩, fun r hr => absurd hr (Nat.not_lt_zero r)⟩, rfl⟩
  constructor
  · intro hl; simp [initM, key.1 hl]
  · intro hl
    simp only [initM]
    exact ite_eq_right (fun h => hl (key.2 h))

end Bits

theorem attnVec_src {W : Type u} (row col wall sflag gflag : W → Int) (nb : Nat → W → W)
    (m p : W → Nat → Int) (path : W → Int) (v : W) (i : Nat) (h1 : 15 ≤ i) (h2 : i ≤ 34) :
    attnVec nb m p path v i =
      stateVec row col wall sflag gflag m p path (nb ((i - 15) / 5) v) (srcCoord i) := by
  rcases (by omega : i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp [attnVec, stateVec, srcCoord]

theorem stateVec_src_bin {W : Type u} (row col wall sflag gflag : W → Int)
    {m p : W → Nat → Int} {path : W → Int} (hb : Bits wall sflag gflag m p path) (x : W) (i : Nat)
    (h1 : 15 ≤ i) (h2 : i ≤ 34) :
    0 ≤ stateVec row col wall sflag gflag m p path x (srcCoord i) ∧
      stateVec row col wall sflag gflag m p path x (srcCoord i) ≤ 1 := by
  rcases (by omega : i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp only [stateVec, srcCoord] <;> norm_num <;>
    first | exact hb.m x _ (by decide) | exact hb.p x _ (by decide) | exact hb.path x

/-! ## The grid -/

section Grid

variable (n : Nat)

def rowG (v : Fin n × Fin n) : Int := (v.1 : Nat)
def colG (v : Fin n × Fin n) : Int := (v.2 : Nat)

theorem gridNb_pos (k : Nat) (hk : k < 4) (v : Fin n × Fin n) :
    rowG n (gridNb n k v) = clampI n (rowG n v + dr k) ∧
      colG n (gridNb n k v) = clampI n (colG n v + dc k) := by
  obtain ⟨r, c⟩ := v
  have hr := r.isLt
  have hc := c.isLt
  rcases grid_cases k hk with rfl | rfl | rfl | rfl <;> simp only [gridNb, dr, dc, clampI, rowG, colG] <;>
    split <;> simp <;> omega

theorem score_cast (S : Fin n × Fin n → Nat → Int)
    (hpos : ∀ v, S v 0 = 1 ∧ S v 1 = rowG n v ∧ S v 2 = colG n v ∧
      S v 3 = rowG n v * rowG n v + colG n v * colG n v)
    (k : Nat) (hk : k < 4) (v j : Fin n × Fin n) :
    scoreR k (fun i => (S v i : ℝ)) (fun i => (S j i : ℝ)) =
      100 * (score (rowG n v + dr k) (colG n v + dc k) (rowG n j) (colG n j) : ℝ) := by
  rw [scoreR_cast, headScore_eq k hk (S v) (S j) (rowG n v) (colG n v) (rowG n j) (colG n j)
    (hpos v).1 (hpos v).2.1 (hpos v).2.2.1 (hpos j).2.1 (hpos j).2.2.1 (hpos j).2.2.2]

theorem rowG_bounds (v : Fin n × Fin n) : 0 ≤ rowG n v ∧ rowG n v < n := by
  have := v.1.isLt; simp only [rowG]; omega
theorem colG_bounds (v : Fin n × Fin n) : 0 ≤ colG n v ∧ colG n v < n := by
  have := v.2.isLt; simp only [colG]; omega

/-- **Attention on the grid.** Head `k` of cell `v` returns the value of cell `gridNb n k v`, up to
`(n² - 1) e^{-100}`, for any coordinate `src` that is 0/1 on every cell. -/
theorem attn_close (S : Fin n × Fin n → Nat → Int)
    (hpos : ∀ v, S v 0 = 1 ∧ S v 1 = rowG n v ∧ S v 2 = colG n v ∧
      S v 3 = rowG n v * rowG n v + colG n v * colG n v)
    (src : Nat) (hbin : ∀ j, 0 ≤ S j src ∧ S j src ≤ 1) (k : Nat) (hk : k < 4) (v : Fin n × Fin n) :
    |∑ j, attnProb (fun x i => (S x i : ℝ)) k v j * (S j src : ℝ) - (S (gridNb n k v) src : ℝ)| ≤
      ((n * n : Nat) - 1 : ℝ) * exp (-100) := by
  have hcard : Fintype.card (Fin n × Fin n) = n * n := by simp
  rw [← hcard]
  apply softmax_avg_close _ (fun j => (S j src : ℝ)) (gridNb n k v) 100
  · intro j hj
    rw [score_cast n S hpos k hk v j, score_cast n S hpos k hk v (gridNb n k v)]
    obtain ⟨hw1, hw2⟩ := gridNb_pos n k hk v
    have hne : ¬ (rowG n j = clampI n (rowG n v + dr k) ∧ colG n j = clampI n (colG n v + dc k)) := by
      rintro ⟨h1, h2⟩
      apply hj
      rw [← hw1] at h1
      rw [← hw2] at h2
      simp only [rowG, colG] at h1 h2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have gap := attention_gap n (rowG n v) (colG n v) (rowG n j) (colG n j) k hk
      (rowG_bounds n v) (colG_bounds n v) (rowG_bounds n j) (colG_bounds n j) hne
    rw [hw1, hw2]
    have gap' : (score (rowG n v + dr k) (colG n v + dc k) (rowG n j) (colG n j) : ℝ) + 1 ≤
        (score (rowG n v + dr k) (colG n v + dc k) (clampI n (rowG n v + dr k))
          (clampI n (colG n v + dc k)) : ℝ) := by exact_mod_cast gap
    linarith
  · intro j
    have a1 : (0 : ℝ) ≤ (S j src : ℝ) := by exact_mod_cast (hbin j).1
    have a2 : (S j src : ℝ) ≤ 1 := by exact_mod_cast (hbin j).2
    have a3 : (0 : ℝ) ≤ (S (gridNb n k v) src : ℝ) := by exact_mod_cast (hbin (gridNb n k v)).1
    have a4 : (S (gridNb n k v) src : ℝ) ≤ 1 := by exact_mod_cast (hbin (gridNb n k v)).2
    rw [abs_le]
    constructor <;> linarith

variable (wall sflag gflag : Fin n × Fin n → Int) (g S : Fin n × Fin n)

/-- The ideal integer state after `t` loops, starting from the embedding. -/
def idealState (t : Nat) : Fin n × Fin n → Nat → Int :=
  stateVec (rowG n) (colG n) wall sflag gflag (mSeq wall (gridNb n) (initM g) t)
    (pSeq wall (gridNb n) (initM g) t) (pathSeq wall (gridNb n) S (initM g) t)

theorem attn_error_bound (hsize : n * n ≤ 2 ^ 90) :
    ((n * n : Nat) - 1 : ℝ) * exp (-100) ≤ 1 / 128 := by
  have h1 : ((n * n : Nat) : ℝ) ≤ 2 ^ 90 := by exact_mod_cast hsize
  have h2 := exp_neg_100_le
  have h3 : (0 : ℝ) ≤ exp (-100) := (exp_pos _).le
  calc ((n * n : Nat) - 1 : ℝ) * exp (-100) ≤ 2 ^ 90 * ((2 : ℝ) ^ 100)⁻¹ :=
        mul_le_mul (by linarith) h2 h3 (by positivity)
    _ ≤ 1 / 128 := by norm_num

/-- **The real network equals the ideal one, given 0/1 path bits.** On an `n × n` maze with `n² ≤ 2^90`, if
the ideal path bits stay `0` or `1`, the published block over the reals, with softmax attention over all cells,
produces exactly the integer state `idealState t` after every loop `t`. -/
theorem real_run_eq_ideal_of_bin (hsize : n * n ≤ 2 ^ 90)
    (hw : ∀ x, 0 ≤ wall x ∧ wall x ≤ 1) (hs : ∀ x, 0 ≤ sflag x ∧ sflag x ≤ 1)
    (hgf : ∀ x, 0 ≤ gflag x ∧ gflag x ≤ 1) (hgo : wall g = 0)
    (hpbin : ∀ t x, 0 ≤ pathSeq wall (gridNb n) S (initM g) t x ∧ pathSeq wall (gridNb n) S (initM g) t x ≤ 1) :
    ∀ t v i, runR (fun x j => (idealState n wall sflag gflag g S 0 x j : ℝ)) t v i =
      (idealState n wall sflag gflag g S t v i : ℝ) := by
  have h0 := init_encodes wall (gridNb n) g hgo
  have hδ := attn_error_bound n hsize
  have hδ0 : (0 : ℝ) ≤ ((n * n : Nat) - 1 : ℝ) * exp (-100) := by
    apply mul_nonneg _ (exp_pos _).le
    have hn : 0 < n := Fin.pos S.1
    have : (1 : ℝ) ≤ ((n * n : Nat) : ℝ) := by exact_mod_cast Nat.mul_pos hn hn
    linarith
  intro t
  induction t with
  | zero => intro v i; rfl
  | succ t ih =>
    intro v o
    have hcur : runR (fun x j => (idealState n wall sflag gflag g S 0 x j : ℝ)) t =
        fun x j => (idealState n wall sflag gflag g S t x j : ℝ) :=
      funext fun x => funext fun j => ih x j
    have hb : Bits wall sflag gflag (mSeq wall (gridNb n) (initM g) t) (pSeq wall (gridNb n) (initM g) t)
        (pathSeq wall (gridNb n) S (initM g) t) :=
      ⟨hw, hs, hgf, mSeq_bin wall (gridNb n) g (initM g) h0 t,
        pSeq_bin wall (gridNb n) g (initM g) (grid_symm n) h0 t,
        hpbin t⟩
    have hpos : ∀ x, idealState n wall sflag gflag g S t x 0 = 1 ∧
        idealState n wall sflag gflag g S t x 1 = rowG n x ∧
        idealState n wall sflag gflag g S t x 2 = colG n x ∧
        idealState n wall sflag gflag g S t x 3 = rowG n x * rowG n x + colG n x * colG n x := fun x => by
      simp [idealState, stateVec]
    show blockR (runR _ t) v o = _
    rw [hcur]
    simp only [blockR]
    set b := postAttn (rowG n) (colG n) wall sflag gflag (gridNb n) (mSeq wall (gridNb n) (initM g) t)
      (pSeq wall (gridNb n) (initM g) t) (pathSeq wall (gridNb n) S (initM g) t) v with hbdef
    set e : Nat → ℝ := fun i => attnR (fun x j => (idealState n wall sflag gflag g S t x j : ℝ)) v i -
      (attnVec (gridNb n) (mSeq wall (gridNb n) (initM g) t) (pSeq wall (gridNb n) (initM g) t)
        (pathSeq wall (gridNb n) S (initM g) t) v i : ℝ) with hedef
    have hfun : (fun i => (idealState n wall sflag gflag g S t v i : ℝ) +
        attnR (fun x j => (idealState n wall sflag gflag g S t x j : ℝ)) v i) =
        fun i => (b i : ℝ) + e i := by
      funext i
      simp only [hbdef, hedef, postAttn, idealState]
      push_cast
      ring
    rw [hfun]
    have he : ∀ i, |e i| ≤ ((n * n : Nat) - 1 : ℝ) * exp (-100) := by
      intro i
      simp only [hedef]
      rw [attnR_eq]
      split
      · next hi =>
        rw [attnVec_src (rowG n) (colG n) wall sflag gflag (gridNb n) _ _ _ v i hi.1 hi.2]
        exact attn_close n (idealState n wall sflag gflag g S t) hpos (srcCoord i)
          (fun j => stateVec_src_bin (rowG n) (colG n) wall sflag gflag hb j i hi.1 hi.2)
          ((i - 15) / 5) (by omega) v
      · next hi =>
        simp only [attnVec, hi, ite_false, Int.cast_zero, sub_zero, abs_zero]
        exact hδ0
    have hsupp : ∀ i, e i ≠ 0 → 15 ≤ i ∧ i ≤ 34 := by
      intro i hi
      by_contra hc
      apply hi
      simp only [hedef]
      rw [attnR_eq]
      simp [attnVec, hc]
    have hr := robust_step b e hδ0 hδ he hsupp o
    rw [hbdef, net_step (rowG n) (colG n) wall sflag gflag (gridNb n) hb v o] at hr
    have hnext : (idealState n wall sflag gflag g S (t + 1) v o : ℝ) =
        (stateVec (rowG n) (colG n) wall sflag gflag
          (modStep wall (gridNb n) (mSeq wall (gridNb n) (initM g) t))
          (fun x k => ptrStep (gridNb n) (mSeq wall (gridNb n) (initM g) t) x k)
          (pathStep (gridNb n) (pathSeq wall (gridNb n) S (initM g) t)
            (pSeq wall (gridNb n) (initM g) t)) v o : ℝ) := rfl
    rw [hnext]
    push_cast at hr
    linarith

/-- **The real network equals the ideal one.** On an `n × n` maze with `n² ≤ 2^90` and a reachable start,
the published block over the reals, with softmax attention over all cells, produces exactly the integer state
`idealState t` after every loop `t`. -/
theorem real_run_eq_ideal (hsize : n * n ≤ 2 ^ 90)
    (hw : ∀ x, 0 ≤ wall x ∧ wall x ≤ 1) (hs : ∀ x, 0 ≤ sflag x ∧ sflag x ≤ 1)
    (hgf : ∀ x, 0 ≤ gflag x ∧ gflag x ≤ 1) (hgo : wall g = 0)
    {d : Nat} (hS : FirstAt (NbAdj (gridNb n)) (Open wall) g d S) :
    ∀ t v i, runR (fun x j => (idealState n wall sflag gflag g S 0 x j : ℝ)) t v i =
      (idealState n wall sflag gflag g S t v i : ℝ) :=
  real_run_eq_ideal_of_bin n wall sflag gflag g S hsize hw hs hgf hgo fun t x => by
    have h0 := init_encodes wall (gridNb n) g hgo
    rcases ((path_sound wall (gridNb n) g (initM g) S (grid_symm n) h0 (grid_opp n) (grid_inj n)
      hS t) x).1 with h | h <;> omega

end Grid

end VerifiedLoopedWSP
