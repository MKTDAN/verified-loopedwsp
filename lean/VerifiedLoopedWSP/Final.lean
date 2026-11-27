import VerifiedLoopedWSP.RealGrid

/-!
# Main theorem: the published LoopedWSP maze transformer solves every maze up to 128 × 128

The input is an `n × n` maze given as characters `ch v ∈ {0 '#', 1 ' ', 2 'S', 3 'G'}`, with one start and one
goal, embedded by the published embedding tables (`embedInt`; the tables have 128 rows, hence `n ≤ 128`). The
published block runs over the reals with softmax attention over all cells for `2 n²` loops (`runR`), and the
published readout gives five logits per cell (`readout`).

`published_net_solves_maze` proves the following, assuming the start is reachable. In every cell, the logit of
the expected token is **strictly** larger than every other logit. The expected token is `#` on walls, `S` and
`G` on start and goal, `o` on the cells of `Chain`, and ` ` elsewhere. `Chain` is a shortest path from start
to goal (`chain_first`, `chain_end`, `chain_adjacent`, `chain_unique`, `chain_exists`).

Scope: exact real arithmetic. The query weights are read as exact multiples of `100 √8`; float64 is not
modelled.
-/

namespace VerifiedLoopedWSP

open Real

def embLookup : List (Nat × Nat × Int) → Nat → Nat → Int
  | [], _, _ => 0
  | (a, o', w) :: l, idx, o => (if a = idx ∧ o' = o then w else 0) + embLookup l idx o

theorem embLookup_zero (l : List (Nat × Nat × Int)) (idx o : Nat) (h : ∀ q ∈ l, q.2.1 ≠ o) :
    embLookup l idx o = 0 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨a, o', w⟩ := q
    have h1 : o' ≠ o := h _ List.mem_cons_self
    simp [embLookup, h1, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem embRow_small : ∀ r, r < 128 → ∀ o, o < 4 →
    embLookup mazeEmbRow r o = (if o = 1 then (r : Int) else if o = 3 then (r : Int) * r else 0) := by
  decide +kernel

theorem embCol_small : ∀ c, c < 128 → ∀ o, o < 4 →
    embLookup mazeEmbCol c o = (if o = 2 then (c : Int) else if o = 3 then (c : Int) * c else 0) := by
  decide +kernel

/-- The character embedding in closed form: constant `1`, wall flag, start flag and path, goal flag and
label `0`. -/
def charClosed (ch o : Nat) : Int :=
  (if o = 0 then 1 else 0) + (if ch = 0 ∧ o = 4 then 1 else 0) +
    (if ch = 2 ∧ (o = 5 ∨ o = 14) then 1 else 0) + (if ch = 3 ∧ (o = 6 ∨ o = 7) then 1 else 0)

theorem embChar_small : ∀ ch, ch < 5 → ∀ o, o < 35 → embLookup mazeEmbChar ch o = charClosed ch o := by
  decide +kernel

theorem embRow_coords : ∀ q ∈ mazeEmbRow, q.2.1 < 4 := by decide +kernel
theorem embCol_coords : ∀ q ∈ mazeEmbCol, q.2.1 < 4 := by decide +kernel
theorem embChar_coords : ∀ q ∈ mazeEmbChar, q.2.1 < 35 := by decide +kernel

theorem embRow_eq (r : Nat) (hr : r < 128) (o : Nat) :
    embLookup mazeEmbRow r o = (if o = 1 then (r : Int) else if o = 3 then (r : Int) * r else 0) := by
  by_cases ho : o < 4
  · exact embRow_small r hr o ho
  · rw [embLookup_zero _ _ _ (fun q hq => by have := embRow_coords q hq; omega)]
    simp [show o ≠ 1 by omega, show o ≠ 3 by omega]

theorem embCol_eq (c : Nat) (hc : c < 128) (o : Nat) :
    embLookup mazeEmbCol c o = (if o = 2 then (c : Int) else if o = 3 then (c : Int) * c else 0) := by
  by_cases ho : o < 4
  · exact embCol_small c hc o ho
  · rw [embLookup_zero _ _ _ (fun q hq => by have := embCol_coords q hq; omega)]
    simp [show o ≠ 2 by omega, show o ≠ 3 by omega]

theorem embChar_eq (ch : Nat) (hch : ch < 5) (o : Nat) : embLookup mazeEmbChar ch o = charClosed ch o := by
  by_cases ho : o < 35
  · exact embChar_small ch hch o ho
  · rw [embLookup_zero _ _ _ (fun q hq => by have := embChar_coords q hq; omega)]
    simp [charClosed, show o ≠ 0 by omega, show o ≠ 4 by omega, show o ≠ 5 by omega, show o ≠ 14 by omega,
      show o ≠ 6 by omega, show o ≠ 7 by omega]

section Maze

variable (n : Nat) (ch : Fin n × Fin n → Nat)

/-- The published embedding of a maze: row table + column table + character table. -/
def embedInt (v : Fin n × Fin n) (o : Nat) : Int :=
  embLookup mazeEmbRow v.1 o + embLookup mazeEmbCol v.2 o + embLookup mazeEmbChar (ch v) o

def wallOf (v : Fin n × Fin n) : Int := if ch v = 0 then 1 else 0
def startOf (v : Fin n × Fin n) : Int := if ch v = 2 then 1 else 0
def goalOf (v : Fin n × Fin n) : Int := if ch v = 3 then 1 else 0

/-- The five readout logits of a cell (`# SGo`); the published `b_out` is zero. -/
noncomputable def readout (h : Nat → ℝ) (tok : Nat) : ℝ := colR mazeWout h tok

variable (g S : Fin n × Fin n)

theorem embed_eq (hn : n ≤ 128) (hch : ∀ v, ch v < 4) (hS : ∀ v, ch v = 2 ↔ v = S)
    (hG : ∀ v, ch v = 3 ↔ v = g) (v : Fin n × Fin n) (o : Nat) :
    embedInt n ch v o =
      idealState n (wallOf n ch) (startOf n ch) (goalOf n ch) g S 0 v o := by
  have hr : (v.1 : Nat) < 128 := by have := v.1.isLt; omega
  have hc : (v.2 : Nat) < 128 := by have := v.2.isLt; omega
  have hcv : ch v < 5 := by have := hch v; omega
  simp only [embedInt]
  rw [embRow_eq _ hr, embCol_eq _ hc, embChar_eq _ hcv]
  simp only [idealState, stateVec, mSeq, pSeq, pathSeq, initM, rowG, colG, wallOf, startOf, goalOf, charClosed]
  have hs := hS v
  have hg := hG v
  have h4 := hch v
  by_cases o0 : o = 0
  · subst o0; simp
  by_cases o1 : o = 1
  · subst o1; simp
  by_cases o2 : o = 2
  · subst o2; simp
  by_cases o3 : o = 3
  · subst o3; simp
  rcases (by omega : ch v = 0 ∨ ch v = 1 ∨ ch v = 2 ∨ ch v = 3) with hv | hv | hv | hv <;>
  · have hvS : (v = S) ↔ ch v = 2 := hs.symm
    have hvG : (v = g) ↔ ch v = 3 := hg.symm
    by_cases o4 : o = 4
    · subst o4; simp [hv]
    by_cases o5 : o = 5
    · subst o5; simp [hv]
    by_cases o6 : o = 6
    · subst o6; simp [hv]
    by_cases o7 : 7 ≤ o ∧ o ≤ 9
    · rcases (by omega : o = 7 ∨ o = 8 ∨ o = 9) with rfl | rfl | rfl <;> simp [hv, hvG]
    by_cases o10 : 10 ≤ o ∧ o ≤ 13
    · simp [o0, o1, o2, o3, o4, o5, o6, o7, o10, show o ≠ 14 by omega, show o ≠ 7 by omega]
    by_cases o14 : o = 14
    · subst o14; simp [hv, hvS]
    simp [o0, o1, o2, o3, o4, o5, o6, o7, o10, o14, show o ≠ 7 by omega]

/-- The token the solution should show at `v`: `#` 0, ` ` 1, `S` 2, `G` 3, `o` 4. -/
def expectedTok (v : Fin n × Fin n) (onPath : Prop) [Decidable onPath] : Nat :=
  if ch v = 0 then 0 else if ch v = 2 then 2 else if ch v = 3 then 3 else if onPath then 4 else 1

theorem readout_cast (s : Nat → Int) (tok : Nat) :
    readout (fun i => (s i : ℝ)) tok = (matCol mazeWout s tok : ℝ) := colR_cast _ _ _

/-- **Main theorem.** The published LoopedWSP maze transformer, run over the reals for `2 n²` loops on any
`n × n` maze with `n ≤ 128`, one start, one goal and a reachable start, outputs in every cell the expected token
with a strict margin: `o` exactly on the cells of `Chain`, a shortest path from start to goal. -/
theorem published_net_solves_maze (hn : n ≤ 128) (hch : ∀ v, ch v < 4)
    (hS : ∀ v, ch v = 2 ↔ v = S) (hG : ∀ v, ch v = 3 ↔ v = g)
    (hreach : ∃ t, Visited (NbAdj (gridNb n)) (Open (wallOf n ch)) g t S) (v : Fin n × Fin n) :
    open Classical in
    ∀ tok, tok < 5 → tok ≠ expectedTok n ch v (∃ i, Chain (wallOf n ch) (gridNb n) g S i v) →
      readout (runR (fun x o => (embedInt n ch x o : ℝ)) (2 * n * n) v) tok <
        readout (runR (fun x o => (embedInt n ch x o : ℝ)) (2 * n * n) v)
          (expectedTok n ch v (∃ i, Chain (wallOf n ch) (gridNb n) g S i v)) := by
  classical
  obtain ⟨t0, ht0⟩ := hreach
  obtain ⟨d, -, hd⟩ := exists_first _ _ g t0 S ht0
  have hgo : wallOf n ch g = 0 := by simp [wallOf, (hG g).2 rfl]
  have hbin : ∀ (f : Fin n × Fin n → Int), (∀ x, f x = 0 ∨ f x = 1) → ∀ x, 0 ≤ f x ∧ f x ≤ 1 :=
    fun f hf x => by rcases hf x with h | h <;> omega
  have hw := hbin (wallOf n ch) (fun x => by unfold wallOf; split <;> simp)
  have hs := hbin (startOf n ch) (fun x => by unfold startOf; split <;> simp)
  have hgf := hbin (goalOf n ch) (fun x => by unfold goalOf; split <;> simp)
  have hsize : n * n ≤ 2 ^ 90 := by
    have : n * n ≤ 128 * 128 := Nat.mul_le_mul hn hn
    omega
  have hemb : (fun x o => (embedInt n ch x o : ℝ)) =
      fun x o => (idealState n (wallOf n ch) (startOf n ch) (goalOf n ch) g S 0 x o : ℝ) := by
    funext x o; rw [embed_eq n ch g S hn hch hS hG x o]
  have hrun := real_run_eq_ideal n (wallOf n ch) (startOf n ch) (goalOf n ch) g S hsize hw hs hgf hgo hd
    (2 * n * n) v
  rw [hemb]
  have hH : runR (fun x o => (idealState n (wallOf n ch) (startOf n ch) (goalOf n ch) g S 0 x o : ℝ))
      (2 * n * n) v = fun i => (idealState n (wallOf n ch) (startOf n ch) (goalOf n ch) g S (2 * n * n) v i : ℝ) :=
    funext hrun
  rw [hH]
  simp only [readout_cast]
  have h0 := init_encodes (wallOf n ch) (gridNb n) g hgo
  obtain ⟨hpath, hpbin⟩ := grid_path_correct n (wallOf n ch) g S (initM g) h0 hd v
  -- A wall cell is never on the path.
  have hwallpath : ch v = 0 → pathSeq (wallOf n ch) (gridNb n) S (initM g) (2 * n * n) v = 0 := by
    intro hv
    rcases hpbin with h | h
    · exact h
    · obtain ⟨i, hi⟩ := hpath.1 h
      have hf := (chain_first (wallOf n ch) (gridNb n) g S hd hi).2
      have hok := visited_ok _ _ g _ v hf.1
      simp [Open, wallOf, hv] at hok
  intro tok htok hne
  simp only [idealState, matCol, mazeWout, stateVec] at *
  simp only [expectedTok] at hne ⊢
  have hv4 := hch v
  rcases (by omega : ch v = 0 ∨ ch v = 1 ∨ ch v = 2 ∨ ch v = 3) with hv | hv | hv | hv
  · have hp := hwallpath hv
    simp [hv, wallOf, startOf, goalOf, hp] at hne ⊢
    rcases (by omega : tok = 1 ∨ tok = 2 ∨ tok = 3 ∨ tok = 4) with rfl | rfl | rfl | rfl <;> simp
  · by_cases hc : ∃ i, Chain (wallOf n ch) (gridNb n) g S i v
    · have hp := hpath.2 hc
      simp [hv, wallOf, startOf, goalOf, hp, hc] at hne ⊢
      rcases (by omega : tok = 0 ∨ tok = 1 ∨ tok = 2 ∨ tok = 3) with rfl | rfl | rfl | rfl <;> simp
    · have hp : pathSeq (wallOf n ch) (gridNb n) S (initM g) (2 * n * n) v = 0 := by
        rcases hpbin with h | h
        · exact h
        · exact absurd (hpath.1 h) hc
      simp [hv, wallOf, startOf, goalOf, hp, hc] at hne ⊢
      rcases (by omega : tok = 0 ∨ tok = 2 ∨ tok = 3 ∨ tok = 4) with rfl | rfl | rfl | rfl <;> simp
  · have hpb : (0 : ℝ) ≤ (pathSeq (wallOf n ch) (gridNb n) S (initM g) (2 * n * n) v : ℝ) ∧
        (pathSeq (wallOf n ch) (gridNb n) S (initM g) (2 * n * n) v : ℝ) ≤ 1 := by
      rcases hpbin with h | h <;> simp [h]
    simp [hv, wallOf, startOf, goalOf] at hne ⊢
    rcases (by omega : tok = 0 ∨ tok = 1 ∨ tok = 3 ∨ tok = 4) with rfl | rfl | rfl | rfl <;> simp <;>
      linarith [hpb.1, hpb.2]
  · have hpb : (0 : ℝ) ≤ (pathSeq (wallOf n ch) (gridNb n) S (initM g) (2 * n * n) v : ℝ) ∧
        (pathSeq (wallOf n ch) (gridNb n) S (initM g) (2 * n * n) v : ℝ) ≤ 1 := by
      rcases hpbin with h | h <;> simp [h]
    simp [hv, wallOf, startOf, goalOf] at hne ⊢
    rcases (by omega : tok = 0 ∨ tok = 1 ∨ tok = 2 ∨ tok = 4) with rfl | rfl | rfl | rfl <;> simp <;>
      linarith [hpb.1, hpb.2]

end Maze

end VerifiedLoopedWSP
