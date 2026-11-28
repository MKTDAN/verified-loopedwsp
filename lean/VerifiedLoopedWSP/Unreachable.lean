import VerifiedLoopedWSP.Final

/-!
# Unreachable start: the network marks no path

`published_net_unreachable` covers the case the main theorem excludes. On an `n × n` maze with `n ≤ 128`, one
start and one goal, if the start can never be reached from the goal, then after the `2 n²` loops every cell's
readout strictly prefers its **input** character: the output is the input maze, with no `o` anywhere.

The reason is `path_only_start`: the path begins at the start, and a cell joins it only through a neighbour on
the path whose pointer is set. Pointers are set only on reached cells (`ptr_one`), and the start is never
reached, so the path never grows.
-/

namespace VerifiedLoopedWSP

open Real

universe u

section General

variable {V : Type u} [DecidableEq V] (wall : V → Int) (nb : Nat → V → V) (g : V) (m0 : V → Nat → Int) (S : V)

/-- If the start is never reached, the start is the only cell on the path, at every loop. -/
theorem path_only_start (hsym : NbSymm nb) (h0 : Encodes wall nb g 0 m0)
    (hun : ∀ t, ¬ Visited (NbAdj nb) (Open wall) g t S) :
    ∀ t v, pathSeq wall nb S m0 t v = if v = S then 1 else 0 := by
  intro t
  induction t with
  | zero => intro v; rfl
  | succ t ih =>
    intro v
    have hz : ∀ k, ¬ JoinCond nb (pathSeq wall nb S m0 t) (pSeq wall nb m0 t) v k := by
      intro k hc
      obtain ⟨-, h1, hp⟩ := hc
      rw [ih] at h1
      have hk : nb k v = S := by
        by_contra hne
        simp [hne] at h1
      rw [hk] at hp
      obtain ⟨s, -, hf, -⟩ := ptr_one wall nb g m0 hsym h0 (by omega : 3 - k < 4) hp
      exact hun s hf.1
    simp only [pathSeq, pathStep, ind, hz, ite_false, ih v]
    simp

end General

section Maze

variable (n : Nat) (ch : Fin n × Fin n → Nat) (g S : Fin n × Fin n)

/-- **Unreachable start.** The published LoopedWSP maze transformer, run over the reals for `2 n²` loops on
any `n × n` maze with `n ≤ 128`, one start and one goal, where the start cannot be reached from the goal,
outputs in every cell its input character (`#`, ` `, `S` or `G`) with a strict margin. No cell is marked `o`. -/
theorem published_net_unreachable (hn : n ≤ 128) (hch : ∀ v, ch v < 4)
    (hS : ∀ v, ch v = 2 ↔ v = S) (hG : ∀ v, ch v = 3 ↔ v = g)
    (hun : ∀ t, ¬ Visited (NbAdj (gridNb n)) (Open (wallOf n ch)) g t S) (v : Fin n × Fin n) :
    ∀ tok, tok < 5 → tok ≠ ch v →
      readout (runR (fun x o => (embedInt n ch x o : ℝ)) (2 * n * n) v) tok <
        readout (runR (fun x o => (embedInt n ch x o : ℝ)) (2 * n * n) v) (ch v) := by
  classical
  have hgo : wallOf n ch g = 0 := by simp [wallOf, (hG g).2 rfl]
  have hbin : ∀ (f : Fin n × Fin n → Int), (∀ x, f x = 0 ∨ f x = 1) → ∀ x, 0 ≤ f x ∧ f x ≤ 1 :=
    fun f hf x => by rcases hf x with h | h <;> omega
  have hw := hbin (wallOf n ch) (fun x => by unfold wallOf; split <;> simp)
  have hs := hbin (startOf n ch) (fun x => by unfold startOf; split <;> simp)
  have hgf := hbin (goalOf n ch) (fun x => by unfold goalOf; split <;> simp)
  have hsize : n * n ≤ 2 ^ 90 := by
    have : n * n ≤ 128 * 128 := Nat.mul_le_mul hn hn
    omega
  have h0 := init_encodes (wallOf n ch) (gridNb n) g hgo
  have honly := path_only_start (wallOf n ch) (gridNb n) g (initM g) S (grid_symm n) h0 hun
  have hpbin : ∀ t x, 0 ≤ pathSeq (wallOf n ch) (gridNb n) S (initM g) t x ∧
      pathSeq (wallOf n ch) (gridNb n) S (initM g) t x ≤ 1 := by
    intro t x
    rw [honly t x]
    split <;> simp
  have hemb : (fun x o => (embedInt n ch x o : ℝ)) =
      fun x o => (idealState n (wallOf n ch) (startOf n ch) (goalOf n ch) g S 0 x o : ℝ) := by
    funext x o; rw [embed_eq n ch g S hn hch hS hG x o]
  have hrun := real_run_eq_ideal_of_bin n (wallOf n ch) (startOf n ch) (goalOf n ch) g S hsize hw hs hgf hgo
    hpbin (2 * n * n) v
  rw [hemb]
  have hH : runR (fun x o => (idealState n (wallOf n ch) (startOf n ch) (goalOf n ch) g S 0 x o : ℝ))
      (2 * n * n) v = fun i => (idealState n (wallOf n ch) (startOf n ch) (goalOf n ch) g S (2 * n * n) v i : ℝ) :=
    funext hrun
  rw [hH]
  simp only [readout_cast]
  have hp := honly (2 * n * n) v
  intro tok htok hne
  simp only [idealState, matCol, mazeWout, stateVec] at *
  have hv4 := hch v
  have hvS : v = S ↔ ch v = 2 := (hS v).symm
  rcases (by omega : ch v = 0 ∨ ch v = 1 ∨ ch v = 2 ∨ ch v = 3) with hv | hv | hv | hv
  · have hp0 : pathSeq (wallOf n ch) (gridNb n) S (initM g) (2 * n * n) v = 0 := by
      rw [hp]; simp [hvS, hv]
    rw [hv] at hne ⊢
    simp [hv, wallOf, startOf, goalOf, hp0]
    rcases (by omega : tok = 1 ∨ tok = 2 ∨ tok = 3 ∨ tok = 4) with rfl | rfl | rfl | rfl <;> simp
  · have hp0 : pathSeq (wallOf n ch) (gridNb n) S (initM g) (2 * n * n) v = 0 := by
      rw [hp]; simp [hvS, hv]
    rw [hv] at hne ⊢
    simp [hv, wallOf, startOf, goalOf, hp0]
    rcases (by omega : tok = 0 ∨ tok = 2 ∨ tok = 3 ∨ tok = 4) with rfl | rfl | rfl | rfl <;> simp
  · have hp1 : pathSeq (wallOf n ch) (gridNb n) S (initM g) (2 * n * n) v = 1 := by
      rw [hp]; simp [hvS, hv]
    rw [hv] at hne ⊢
    simp [hv, wallOf, startOf, goalOf, hp1]
    rcases (by omega : tok = 0 ∨ tok = 1 ∨ tok = 3 ∨ tok = 4) with rfl | rfl | rfl | rfl <;> simp
    norm_num
  · have hp0 : pathSeq (wallOf n ch) (gridNb n) S (initM g) (2 * n * n) v = 0 := by
      rw [hp]; simp [hvS, hv]
    rw [hv] at hne ⊢
    simp [hv, wallOf, startOf, goalOf, hp0]
    rcases (by omega : tok = 0 ∨ tok = 1 ∨ tok = 2 ∨ tok = 4) with rfl | rfl | rfl | rfl <;> simp

end Maze

end VerifiedLoopedWSP
