import VerifiedLoopedWSP.FloatAttn
import VerifiedLoopedWSP.Unreachable

/-!
# Float64, part 4: the float64 run equals the ideal run at every loop

`BlockF` is one float64 loop of the published block over every cell (attention, then MLP), and `float_run_eq_ideal`
proves by induction that **any** float64 run satisfying it, started from the ideal initial state, equals the ideal
integer run `idealState t` after every loop `t`, exactly.

Each loop: on the exact state, float attention gives the ideal post-attention state up to tiny floats in scratch
slots whose copied bit is `0` (`float_attn_step`); the float MLP removes them and returns exactly the ideal next
state (`float_mlp_step`), which is one step of the wave, pointers and path (`net_step`).
-/

namespace VerifiedLoopedWSP

open Real Finset

section Grid

variable (n : Nat)

/-- One float64 loop of the published block: for every cell, float attention then the float MLP. -/
def BlockF [Nonempty (Fin n × Fin n)] (rnd fexp : ℝ → ℝ)
    (scoreSem : ((Fin n × Fin n) → Nat → ℝ) → Nat → Fin n × Fin n → Fin n × Fin n → ℝ → Prop)
    (H H' : Fin n × Fin n → Nat → ℝ) : Prop :=
  ∀ v, ∃ h1, AttnF n rnd fexp scoreSem H v h1 ∧ MlpF rnd h1 (H' v)

theorem stateVec_bound (hn : n ≤ 128) {wall sflag gflag : Fin n × Fin n → Int}
    {m p : Fin n × Fin n → Nat → Int} {path : Fin n × Fin n → Int} (hb : Bits wall sflag gflag m p path)
    (x : Fin n × Fin n) (i : Nat) :
    |stateVec (rowG n) (colG n) wall sflag gflag m p path x i| ≤ 2 ^ 16 := by
  have hr := rowG_bounds n x
  have hc := colG_bounds n x
  have hn' : (n : ℤ) ≤ 128 := by exact_mod_cast hn
  unfold stateVec
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  · norm_num
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> nlinarith
  · have := hb.wall x; rw [abs_le]; constructor <;> omega
  · have := hb.sflag x; rw [abs_le]; constructor <;> omega
  · have := hb.gflag x; rw [abs_le]; constructor <;> omega
  · have := hb.m x (i - 7) (by omega); rw [abs_le]; constructor <;> omega
  · have := hb.p x (i - 10) (by omega); rw [abs_le]; constructor <;> omega
  · have := hb.path x; rw [abs_le]; constructor <;> omega
  · norm_num

variable (wall sflag gflag : Fin n × Fin n → Int) (g S : Fin n × Fin n)

/-- **The float64 run equals the ideal run.** On an `n × n` maze with `n ≤ 128`, any float64 run of the published
block (under `RoundModel`, `ExpModel` and `ScoreBound`), started from the ideal initial state, equals the ideal
integer run `idealState t` after every loop `t`, provided the ideal path bits stay `0/1` (true for every maze with
one start and one goal: `path_sound`, `path_only_start`). -/
theorem float_run_eq_ideal [Nonempty (Fin n × Fin n)] {rnd fexp : ℝ → ℝ} (hR : RoundModel rnd)
    (hE : ExpModel rnd fexp)
    {scoreSem : ((Fin n × Fin n) → Nat → ℝ) → Nat → Fin n × Fin n → Fin n × Fin n → ℝ → Prop}
    (hSc : ScoreBound n scoreSem) (hn : n ≤ 128)
    (hw : ∀ x, 0 ≤ wall x ∧ wall x ≤ 1) (hs : ∀ x, 0 ≤ sflag x ∧ sflag x ≤ 1)
    (hgf : ∀ x, 0 ≤ gflag x ∧ gflag x ≤ 1) (hgo : wall g = 0)
    (hpbin : ∀ t x, 0 ≤ pathSeq wall (gridNb n) S (initM g) t x ∧ pathSeq wall (gridNb n) S (initM g) t x ≤ 1)
    {Hs : Nat → Fin n × Fin n → Nat → ℝ}
    (h0 : Hs 0 = fun x o => (idealState n wall sflag gflag g S 0 x o : ℝ))
    (hstep : ∀ t, BlockF n rnd fexp scoreSem (Hs t) (Hs (t + 1))) :
    ∀ t, Hs t = fun x o => (idealState n wall sflag gflag g S t x o : ℝ) := by
  have hinit := init_encodes wall (gridNb n) g hgo
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    funext v o
    set St := idealState n wall sflag gflag g S t with hSt
    have hb : Bits wall sflag gflag (mSeq wall (gridNb n) (initM g) t) (pSeq wall (gridNb n) (initM g) t)
        (pathSeq wall (gridNb n) S (initM g) t) :=
      ⟨hw, hs, hgf, mSeq_bin wall (gridNb n) g (initM g) hinit t,
        pSeq_bin wall (gridNb n) g (initM g) (grid_symm n) hinit t, hpbin t⟩
    have hpos : ∀ x, St x 0 = 1 ∧ St x 1 = rowG n x ∧ St x 2 = colG n x ∧
        St x 3 = rowG n x * rowG n x + colG n x * colG n x := fun x => by
      simp [hSt, idealState, stateVec]
    have hsrc : ∀ j i, 15 ≤ i → i ≤ 34 → St j (srcCoord i) = 0 ∨ St j (srcCoord i) = 1 := by
      intro j i h1 h2
      have := stateVec_src_bin (rowG n) (colG n) wall sflag gflag hb j i h1 h2
      simp only [hSt, idealState]
      omega
    have hscr : ∀ j i, 15 ≤ i → i ≤ 34 → St j i = 0 := by
      intro j i h1 h2
      simp only [hSt, idealState, stateVec]
      have : ¬ (7 ≤ i ∧ i ≤ 9) := by omega
      have : ¬ (10 ≤ i ∧ i ≤ 13) := by omega
      simp [*, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega,
        show i ≠ 4 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega, show i ≠ 14 by omega]
    have hSb16 : ∀ j i, |St j i| ≤ 2 ^ 16 := fun j i => stateVec_bound n hn hb j i
    have hSb : ∀ j i, |St j i| ≤ 2 ^ 20 := fun j i => (hSb16 j i).trans (by norm_num)
    obtain ⟨h1, ha, hm⟩ := hstep t v
    rw [ih] at ha
    have hnear := float_attn_step n hR hE hSc hn St hpos hsrc hscr hSb v ha
    -- the post-attention state is `postAttn`
    have hpa : (fun o => St v o + if 15 ≤ o ∧ o ≤ 34 then St (gridNb n ((o - 15) / 5) v) (srcCoord o) else 0) =
        postAttn (rowG n) (colG n) wall sflag gflag (gridNb n) (mSeq wall (gridNb n) (initM g) t)
          (pSeq wall (gridNb n) (initM g) t) (pathSeq wall (gridNb n) S (initM g) t) v := by
      funext i
      simp only [postAttn]
      by_cases hi : 15 ≤ i ∧ i ≤ 34
      · rw [attnVec_src (rowG n) (colG n) wall sflag gflag (gridNb n) _ _ _ v i hi.1 hi.2]
        simp [hi, hSt, idealState]
      · simp [hi, attnVec, hSt, idealState]
    rw [hpa] at hnear
    have hbB : ∀ i, |postAttn (rowG n) (colG n) wall sflag gflag (gridNb n) (mSeq wall (gridNb n) (initM g) t)
        (pSeq wall (gridNb n) (initM g) t) (pathSeq wall (gridNb n) S (initM g) t) v i| ≤ 2 ^ 20 := by
      intro i
      rw [← hpa]
      beta_reduce
      have h1' := abs_le.mp (hSb16 v i)
      split_ifs with hi
      · have := hsrc (gridNb n ((i - 15) / 5) v) i hi.1 hi.2
        rw [abs_le]; constructor <;> omega
      · rw [add_zero, abs_le]; constructor <;> omega
    rw [float_mlp_step hR hbB hnear hm o, net_step (rowG n) (colG n) wall sflag gflag (gridNb n) hb v o]
    have hnext : (idealState n wall sflag gflag g S (t + 1) v o : ℝ) =
        (stateVec (rowG n) (colG n) wall sflag gflag (modStep wall (gridNb n) (mSeq wall (gridNb n) (initM g) t))
          (fun x k => ptrStep (gridNb n) (mSeq wall (gridNb n) (initM g) t) x k)
          (pathStep (gridNb n) (pathSeq wall (gridNb n) S (initM g) t) (pSeq wall (gridNb n) (initM g) t))
          v o : ℝ) := rfl
    rw [hnext]
    push_cast
    ring

end Grid

/-! ## Embedding and readout in floating point; the end-to-end theorems -/

section Maze

variable (n : Nat) (ch : Fin n × Fin n → Nat)

/-- The float64 embedding: `h = E_row[r] + E_col[c] + E_char[ch]`, each addition rounded. -/
def EmbF (rnd : ℝ → ℝ) (H0 : Fin n × Fin n → Nat → ℝ) : Prop :=
  ∀ v o, H0 v o = rnd (rnd ((embLookup mazeEmbRow v.1 o : ℝ) + (embLookup mazeEmbCol v.2 o : ℝ)) +
    (embLookup mazeEmbChar (ch v) o : ℝ))

theorem rnd_int {rnd : ℝ → ℝ} (hR : RoundModel rnd) (a : Int) (ha : |a| ≤ 2 ^ 40) : rnd (a : ℝ) = a := by
  have hq : |2 * a| ≤ 2 ^ 42 := by rw [abs_le]; have := abs_le.mp ha; constructor <;> omega
  have := hR.exact_half (2 * a) hq
  push_cast at this
  rwa [show (2 : ℝ) * (a : ℝ) / 2 = a by ring] at this

theorem embF_exact {rnd : ℝ → ℝ} (hR : RoundModel rnd) (hn : n ≤ 128) (hch : ∀ v, ch v < 4)
    {H0 : Fin n × Fin n → Nat → ℝ} (h0 : EmbF n ch rnd H0) : H0 = fun x o => (embedInt n ch x o : ℝ) := by
  funext v o
  have hr : (v.1 : Nat) < 128 := by have := v.1.isLt; omega
  have hc : (v.2 : Nat) < 128 := by have := v.2.isLt; omega
  have hb1 : |embLookup mazeEmbRow v.1 o| ≤ 2 ^ 14 := by
    rw [embRow_eq _ hr]
    split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith
  have hb2 : |embLookup mazeEmbCol v.2 o| ≤ 2 ^ 14 := by
    rw [embCol_eq _ hc]
    split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith
  have hb3 : |embLookup mazeEmbChar (ch v) o| ≤ 4 := by
    rw [embChar_eq _ (by have := hch v; omega)]
    unfold charClosed
    split_ifs <;> norm_num
  have e1 := abs_le.mp hb1
  have e2 := abs_le.mp hb2
  have e3 := abs_le.mp hb3
  rw [h0 v o]
  have s1 : (embLookup mazeEmbRow v.1 o : ℝ) + (embLookup mazeEmbCol v.2 o : ℝ) =
      ((embLookup mazeEmbRow v.1 o + embLookup mazeEmbCol v.2 o : ℤ) : ℝ) := by push_cast; ring
  rw [s1, rnd_int hR _ (by rw [abs_le]; constructor <;> omega)]
  have s2 : ((embLookup mazeEmbRow v.1 o + embLookup mazeEmbCol v.2 o : ℤ) : ℝ) +
      (embLookup mazeEmbChar (ch v) o : ℝ) = (embedInt n ch v o : ℝ) := by
    simp only [embedInt]; push_cast; ring
  rw [s2, rnd_int hR _ (by simp only [embedInt]; rw [abs_le]; constructor <;> omega)]

theorem matCol_bound (M : List (Nat × Nat × Int)) (a : Nat → Int) (hw : ∀ t ∈ M, -8 ≤ t.2.2 ∧ t.2.2 ≤ 8)
    (ha : ∀ i, |a i| ≤ 2 ^ 20) (o : Nat) : |matCol M a o| ≤ M.length * 2 ^ 23 := by
  induction M with
  | nil => simp [matCol]
  | cons t M ih =>
    obtain ⟨i, o', w⟩ := t
    have hq := hw (i, o', w) List.mem_cons_self
    have ih' := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    have hai := abs_le.mp (ha i)
    simp only [matCol, List.length_cons]
    push_cast
    have : |(if o' = o then w * a i else 0)| ≤ 2 ^ 23 := by
      split_ifs
      · rw [abs_le]; constructor <;> nlinarith [hq.1, hq.2]
      · norm_num
    exact (abs_add_le _ _).trans (by linarith)

theorem wout_small : ∀ t ∈ mazeWout, -8 ≤ t.2.2 ∧ t.2.2 ≤ 8 := by decide

theorem wout_len : mazeWout.length ≤ 2 ^ 10 := by decide

variable (g S : Fin n × Fin n)

/-- On a float64 run that equals the ideal run, each float64 logit equals the exact-arithmetic logit. -/
theorem float_logit_eq [Nonempty (Fin n × Fin n)] {rnd : ℝ → ℝ} (hR : RoundModel rnd) (hn : n ≤ 128)
    (hch : ∀ v, ch v < 4) (hS : ∀ v, ch v = 2 ↔ v = S) (hG : ∀ v, ch v = 3 ↔ v = g)
    (hpbin : ∀ t x, 0 ≤ pathSeq (wallOf n ch) (gridNb n) S (initM g) t x ∧
      pathSeq (wallOf n ch) (gridNb n) S (initM g) t x ≤ 1)
    {H : Fin n × Fin n → Nat → ℝ} (T : Nat)
    (hH : H = fun x o => (idealState n (wallOf n ch) (startOf n ch) (goalOf n ch) g S T x o : ℝ))
    (v : Fin n × Fin n) (tok : Nat) {y : ℝ} (hy : FCol rnd mazeWout (H v) tok y) :
    rnd (y + 0) = readout (runR (fun x o => (embedInt n ch x o : ℝ)) T v) tok := by
  have hgo : wallOf n ch g = 0 := by simp [wallOf, (hG g).2 rfl]
  have hbin : ∀ (f : Fin n × Fin n → Int), (∀ x, f x = 0 ∨ f x = 1) → ∀ x, 0 ≤ f x ∧ f x ≤ 1 :=
    fun f hf x => by rcases hf x with h | h <;> omega
  have hw := hbin (wallOf n ch) (fun x => by unfold wallOf; split <;> simp)
  have hs := hbin (startOf n ch) (fun x => by unfold startOf; split <;> simp)
  have hgf := hbin (goalOf n ch) (fun x => by unfold goalOf; split <;> simp)
  have hinit := init_encodes (wallOf n ch) (gridNb n) g hgo
  have hb : Bits (wallOf n ch) (startOf n ch) (goalOf n ch) (mSeq (wallOf n ch) (gridNb n) (initM g) T)
      (pSeq (wallOf n ch) (gridNb n) (initM g) T) (pathSeq (wallOf n ch) (gridNb n) S (initM g) T) :=
    ⟨hw, hs, hgf, mSeq_bin _ (gridNb n) g (initM g) hinit T,
      pSeq_bin _ (gridNb n) g (initM g) (grid_symm n) hinit T, hpbin T⟩
  have hSb : ∀ i, |idealState n (wallOf n ch) (startOf n ch) (goalOf n ch) g S T v i| ≤ 2 ^ 20 :=
    fun i => (stateVec_bound n hn hb v i).trans (by norm_num)
  rw [hH] at hy
  have hy' := fcol_exact hR mazeWout _ wout_small hSb wout_len hy
  have hsize : n * n ≤ 2 ^ 90 := by
    have : n * n ≤ 128 * 128 := Nat.mul_le_mul hn hn
    omega
  have hemb : (fun x o => (embedInt n ch x o : ℝ)) =
      fun x o => (idealState n (wallOf n ch) (startOf n ch) (goalOf n ch) g S 0 x o : ℝ) := by
    funext x o; rw [embed_eq n ch g S hn hch hS hG x o]
  have hrun := real_run_eq_ideal_of_bin n (wallOf n ch) (startOf n ch) (goalOf n ch) g S hsize hw hs hgf hgo
    hpbin T v
  rw [hemb]
  have hH' : runR (fun x o => (idealState n (wallOf n ch) (startOf n ch) (goalOf n ch) g S 0 x o : ℝ)) T v =
      fun i => (idealState n (wallOf n ch) (startOf n ch) (goalOf n ch) g S T v i : ℝ) := funext hrun
  rw [hH', readout_cast, add_zero, hy']
  have hm : |matCol mazeWout (idealState n (wallOf n ch) (startOf n ch) (goalOf n ch) g S T v) tok| ≤ 2 ^ 40 := by
    exact (matCol_bound mazeWout _ wout_small hSb tok).trans (by
      have : (mazeWout.length : ℤ) = 8 := by decide
      rw [this]; norm_num)
  exact rnd_int hR _ hm

variable [Nonempty (Fin n × Fin n)]

/-- **Main theorem, float64.** Under the binary64 rounding model (`RoundModel`), the `exp` facts (`ExpModel`) and
the score bound (`ScoreBound`), **every** float64 run of the published LoopedWSP maze transformer on an `n × n`
maze with `n ≤ 128`, one start, one goal and a reachable start (embedding, `2 n²` loops and readout, each sum in
any order) outputs in every cell the expected token with a strict margin: `o` exactly on a shortest path. -/
theorem float_net_solves_maze {rnd fexp : ℝ → ℝ} (hR : RoundModel rnd) (hE : ExpModel rnd fexp)
    {scoreSem : ((Fin n × Fin n) → Nat → ℝ) → Nat → Fin n × Fin n → Fin n × Fin n → ℝ → Prop}
    (hSc : ScoreBound n scoreSem) (hn : n ≤ 128) (hch : ∀ v, ch v < 4)
    (hS : ∀ v, ch v = 2 ↔ v = S) (hG : ∀ v, ch v = 3 ↔ v = g)
    (hreach : ∃ t, Visited (NbAdj (gridNb n)) (Open (wallOf n ch)) g t S)
    {Hs : Nat → Fin n × Fin n → Nat → ℝ} (h0 : EmbF n ch rnd (Hs 0))
    (hstep : ∀ t, BlockF n rnd fexp scoreSem (Hs t) (Hs (t + 1))) (v : Fin n × Fin n) :
    open Classical in
    ∀ tok, tok < 5 → tok ≠ expectedTok n ch v (∃ i, Chain (wallOf n ch) (gridNb n) g S i v) →
      ∀ y y', FCol rnd mazeWout (Hs (2 * n * n) v) tok y →
        FCol rnd mazeWout (Hs (2 * n * n) v) (expectedTok n ch v (∃ i, Chain (wallOf n ch) (gridNb n) g S i v)) y' →
        rnd (y + 0) < rnd (y' + 0) := by
  classical
  obtain ⟨t0, ht0⟩ := hreach
  obtain ⟨d, -, hd⟩ := exists_first _ _ g t0 S ht0
  have hgo : wallOf n ch g = 0 := by simp [wallOf, (hG g).2 rfl]
  have hbin : ∀ (f : Fin n × Fin n → Int), (∀ x, f x = 0 ∨ f x = 1) → ∀ x, 0 ≤ f x ∧ f x ≤ 1 :=
    fun f hf x => by rcases hf x with h | h <;> omega
  have hw := hbin (wallOf n ch) (fun x => by unfold wallOf; split <;> simp)
  have hs := hbin (startOf n ch) (fun x => by unfold startOf; split <;> simp)
  have hgf := hbin (goalOf n ch) (fun x => by unfold goalOf; split <;> simp)
  have hinit := init_encodes (wallOf n ch) (gridNb n) g hgo
  have hpbin : ∀ t x, 0 ≤ pathSeq (wallOf n ch) (gridNb n) S (initM g) t x ∧
      pathSeq (wallOf n ch) (gridNb n) S (initM g) t x ≤ 1 := fun t x => by
    rcases ((path_sound (wallOf n ch) (gridNb n) g (initM g) S (grid_symm n) hinit (grid_opp n) (grid_inj n)
      hd t) x).1 with h | h <;> omega
  have h0' : Hs 0 = fun x o => (idealState n (wallOf n ch) (startOf n ch) (goalOf n ch) g S 0 x o : ℝ) := by
    rw [embF_exact n ch hR hn hch h0]
    funext x o; rw [embed_eq n ch g S hn hch hS hG x o]
  have hrun := float_run_eq_ideal n (wallOf n ch) (startOf n ch) (goalOf n ch) g S hR hE hSc hn hw hs hgf hgo
    hpbin h0' hstep (2 * n * n)
  intro tok htok hne y y' hy hy'
  rw [float_logit_eq n ch g S hR hn hch hS hG hpbin (2 * n * n) hrun v tok hy,
    float_logit_eq n ch g S hR hn hch hS hG hpbin (2 * n * n) hrun v _ hy']
  exact published_net_solves_maze n ch g S hn hch hS hG ⟨t0, ht0⟩ v tok htok hne

/-- **Unreachable start, float64.** Same assumptions, but the start cannot be reached from the goal: every
float64 run outputs in every cell its input character with a strict margin, and no cell is marked `o`. -/
theorem float_net_unreachable {rnd fexp : ℝ → ℝ} (hR : RoundModel rnd) (hE : ExpModel rnd fexp)
    {scoreSem : ((Fin n × Fin n) → Nat → ℝ) → Nat → Fin n × Fin n → Fin n × Fin n → ℝ → Prop}
    (hSc : ScoreBound n scoreSem) (hn : n ≤ 128) (hch : ∀ v, ch v < 4)
    (hS : ∀ v, ch v = 2 ↔ v = S) (hG : ∀ v, ch v = 3 ↔ v = g)
    (hun : ∀ t, ¬ Visited (NbAdj (gridNb n)) (Open (wallOf n ch)) g t S)
    {Hs : Nat → Fin n × Fin n → Nat → ℝ} (h0 : EmbF n ch rnd (Hs 0))
    (hstep : ∀ t, BlockF n rnd fexp scoreSem (Hs t) (Hs (t + 1))) (v : Fin n × Fin n) :
    ∀ tok, tok < 5 → tok ≠ ch v →
      ∀ y y', FCol rnd mazeWout (Hs (2 * n * n) v) tok y → FCol rnd mazeWout (Hs (2 * n * n) v) (ch v) y' →
        rnd (y + 0) < rnd (y' + 0) := by
  have hgo : wallOf n ch g = 0 := by simp [wallOf, (hG g).2 rfl]
  have hbin : ∀ (f : Fin n × Fin n → Int), (∀ x, f x = 0 ∨ f x = 1) → ∀ x, 0 ≤ f x ∧ f x ≤ 1 :=
    fun f hf x => by rcases hf x with h | h <;> omega
  have hw := hbin (wallOf n ch) (fun x => by unfold wallOf; split <;> simp)
  have hs := hbin (startOf n ch) (fun x => by unfold startOf; split <;> simp)
  have hgf := hbin (goalOf n ch) (fun x => by unfold goalOf; split <;> simp)
  have hinit := init_encodes (wallOf n ch) (gridNb n) g hgo
  have honly := path_only_start (wallOf n ch) (gridNb n) g (initM g) S (grid_symm n) hinit hun
  have hpbin : ∀ t x, 0 ≤ pathSeq (wallOf n ch) (gridNb n) S (initM g) t x ∧
      pathSeq (wallOf n ch) (gridNb n) S (initM g) t x ≤ 1 := by
    intro t x
    rw [honly t x]
    split <;> simp
  have h0' : Hs 0 = fun x o => (idealState n (wallOf n ch) (startOf n ch) (goalOf n ch) g S 0 x o : ℝ) := by
    rw [embF_exact n ch hR hn hch h0]
    funext x o; rw [embed_eq n ch g S hn hch hS hG x o]
  have hrun := float_run_eq_ideal n (wallOf n ch) (startOf n ch) (goalOf n ch) g S hR hE hSc hn hw hs hgf hgo
    hpbin h0' hstep (2 * n * n)
  intro tok htok hne y y' hy hy'
  rw [float_logit_eq n ch g S hR hn hch hS hG hpbin (2 * n * n) hrun v tok hy,
    float_logit_eq n ch g S hR hn hch hS hG hpbin (2 * n * n) hrun v _ hy']
  exact published_net_unreachable n ch g S hn hch hS hG hun v tok htok hne

end Maze

end VerifiedLoopedWSP
