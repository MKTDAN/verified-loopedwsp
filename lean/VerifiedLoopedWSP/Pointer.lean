import VerifiedLoopedWSP.Wave

/-!
# Layer B, part 5: the pointers point one step closer to the goal

`mlp_ptrD .. mlp_ptrU` state that the published MLP sets pointer `k` of a cell when the cell has label `i`,
neighbour `k` has label `i - 1 (mod 3)`, and no earlier neighbour (in D L R U order) does. `ptrStep` is that
rule. `ptr_correct` shows that, once a cell has been reached, the rule selects the first neighbour that was
reached exactly one loop earlier, that is, the first neighbour one step closer to the goal.

The only fact about the grid used is that it is symmetric: if `v` reads `u` through some head, `u` reads `v`
through some head (`NbSymm`). On the border a head reads the cell itself, which is trivially symmetric.
-/

namespace VerifiedLoopedWSP

universe u

variable {V : Type u}

section

variable (adj : V → V → Prop) (ok : V → Prop) (g : V)

theorem first_le {s r : Nat} {v : V} (h : FirstAt adj ok g s v) (hv : Visited adj ok g r v) : s ≤ r :=
  Nat.le_of_not_lt fun hl => h.2 r hl hv

end

variable (wall : V → Int) (nb : Nat → V → V) (g : V)

/-- Every head is answered by a head in the opposite direction. -/
def NbSymm : Prop := ∀ k v, k < 4 → ∃ k', k' < 4 ∧ nb k' (nb k v) = v

/-- Neighbours are first reached at most one loop apart. -/
theorem nb_first_bounds (hsym : NbSymm nb) {s s' k : Nat} {v : V}
    (hv : FirstAt (NbAdj nb) (Open wall) g s v) (hk : k < 4)
    (hu : FirstAt (NbAdj nb) (Open wall) g s' (nb k v)) : s ≤ s' + 1 ∧ s' ≤ s + 1 := by
  have okv := visited_ok _ _ g s v hv.1
  have oku := visited_ok _ _ g s' _ hu.1
  obtain ⟨k', hk', hback⟩ := hsym k v hk
  exact ⟨first_le _ _ g hv (Or.inr ⟨okv, nb k v, ⟨k, hk, rfl⟩, hu.1⟩),
    first_le _ _ g hu (Or.inr ⟨oku, v, ⟨k', hk', hback⟩, hv.1⟩)⟩

/-- A neighbour carries the label "one less than `v`'s" iff it was first reached exactly one loop before `v`. -/
theorem nb_label (hsym : NbSymm nb) {t s k : Nat} {m : V → Nat → Int} {v : V}
    (hm : Encodes wall nb g t m) (hv : FirstAt (NbAdj nb) (Open wall) g s v) (hst : s ≤ t) (hk : k < 4) :
    m (nb k v) ((s % 3 + 2) % 3) = 1 ↔ 1 ≤ s ∧ FirstAt (NbAdj nb) (Open wall) g (s - 1) (nb k v) := by
  rw [encodes_one wall nb g hm (Nat.mod_lt _ (by decide))]
  constructor
  · rintro ⟨s', -, hf', hmod⟩
    have hb := nb_first_bounds wall nb g hsym hv hk hf'
    have hs' : s' + 1 = s := by omega
    refine ⟨by omega, ?_⟩
    rw [show s - 1 = s' by omega]
    exact hf'
  · rintro ⟨h1, hf'⟩
    exact ⟨s - 1, by omega, hf', by omega⟩

theorem own_label {t s i : Nat} {m : V → Nat → Int} {v : V}
    (hm : Encodes wall nb g t m) (hv : FirstAt (NbAdj nb) (Open wall) g s v) (hst : s ≤ t) (hi : i < 3) :
    m v i = 1 ↔ i = s % 3 := by
  rw [encodes_one wall nb g hm hi]
  constructor
  · rintro ⟨s', -, hf', hmod⟩
    rw [← first_unique _ _ g hv hf'] at hmod
    omega
  · intro h
    exact ⟨s, hst, hv, h.symm⟩

theorem encodes_zero_iff {t p : Nat} {m : V → Nat → Int} (hm : Encodes wall nb g t m) (x : V) (hp : p < 3) :
    m x p = 0 ↔ ¬ m x p = 1 := by
  by_cases hl : Label (NbAdj nb) (Open wall) g t x p
  · have := (hm x p hp).1 hl; omega
  · have := (hm x p hp).2 hl; omega

/-- The pointer update the published MLP computes (`mlp_ptrD .. mlp_ptrU`): sum over the cell's three label
bits. -/
def ptrStep (m : V → Nat → Int) (v : V) (k : Nat) : Int :=
  (if m v 0 = 1 ∧ (∀ j, j < k → m (nb j v) 2 = 0) ∧ m (nb k v) 2 = 1 then 1 else 0) +
  (if m v 1 = 1 ∧ (∀ j, j < k → m (nb j v) 0 = 0) ∧ m (nb k v) 0 = 1 then 1 else 0) +
  (if m v 2 = 1 ∧ (∀ j, j < k → m (nb j v) 1 = 0) ∧ m (nb k v) 1 = 1 then 1 else 0)

/-- `v`'s neighbour `k` is the first one (in D L R U order) that is one step closer to the goal. -/
def FirstCloser (s : Nat) (v : V) (k : Nat) : Prop :=
  1 ≤ s ∧ FirstAt (NbAdj nb) (Open wall) g (s - 1) (nb k v) ∧
    ∀ j, j < k → ¬ FirstAt (NbAdj nb) (Open wall) g (s - 1) (nb j v)

theorem dead_term {P Q : Prop} [Decidable P] [Decidable (P ∧ Q)] (h : ¬ P) :
    (if P ∧ Q then (1 : Int) else 0) = 0 := by
  rw [ite_eq_right_iff]; intro hc; exact absurd hc.1 h

theorem live_term (hsym : NbSymm nb) {t s k p : Nat} {m : V → Nat → Int} {v : V} {P : Prop} [Decidable P]
    (hm : Encodes wall nb g t m) (hv : FirstAt (NbAdj nb) (Open wall) g s v) (hst : s ≤ t) (hk : k < 4)
    (hP : P) (hp : (s % 3 + 2) % 3 = p) [Decidable (FirstCloser wall nb g s v k)] :
    (if P ∧ (∀ j, j < k → m (nb j v) p = 0) ∧ m (nb k v) p = 1 then (1 : Int) else 0) =
      if FirstCloser wall nb g s v k then 1 else 0 := by
  have nbl : ∀ j, j < 4 → (m (nb j v) p = 1 ↔ 1 ≤ s ∧ FirstAt (NbAdj nb) (Open wall) g (s - 1) (nb j v)) :=
    fun j hj => hp ▸ nb_label wall nb g hsym hm hv hst hj
  have hp3 : p < 3 := hp ▸ Nat.mod_lt _ (by decide)
  by_cases hc : FirstCloser wall nb g s v k
  · rw [ite_eq_left_iff.mpr (fun h => absurd hc h), ite_eq_left_iff.mpr]
    intro hn
    exact absurd ⟨hP, fun j hj => (encodes_zero_iff wall nb g hm _ hp3).2
        (fun h1 => hc.2.2 j hj ((nbl j (by omega)).1 h1).2),
      (nbl k hk).2 ⟨hc.1, hc.2.1⟩⟩ hn
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hc), ite_eq_right_iff.mpr]
    rintro ⟨-, hlt, hk1⟩
    obtain ⟨h1, hf⟩ := (nbl k hk).1 hk1
    exact absurd ⟨h1, hf, fun j hj hfj => by
      have := hlt j hj
      rw [(encodes_zero_iff wall nb g hm _ hp3)] at this
      exact this ((nbl j (by omega)).2 ⟨h1, hfj⟩)⟩ hc

/-- **Pointers are correct.** For a cell first reached at loop `s ≤ t`, the pointer update sets pointer `k`
exactly when neighbour `k` is the first neighbour one step closer to the goal. (For the goal itself, `s = 0`,
no pointer is set.) -/
theorem ptr_correct (hsym : NbSymm nb) {t s k : Nat} {m : V → Nat → Int} {v : V}
    (hm : Encodes wall nb g t m) (hv : FirstAt (NbAdj nb) (Open wall) g s v) (hst : s ≤ t) (hk : k < 4)
    [Decidable (FirstCloser wall nb g s v k)] :
    ptrStep nb m v k = if FirstCloser wall nb g s v k then 1 else 0 := by
  have own := fun i (hi : i < 3) => own_label wall nb g hm hv hst hi
  unfold ptrStep
  have : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases this with h | h | h
  · rw [live_term wall nb g hsym hm hv hst hk ((own 0 (by decide)).2 (by omega)) (by omega),
      dead_term (fun e => by have := (own 1 (by decide)).1 e; omega),
      dead_term (fun e => by have := (own 2 (by decide)).1 e; omega)]
    omega
  · rw [dead_term (fun e => by have := (own 0 (by decide)).1 e; omega),
      live_term wall nb g hsym hm hv hst hk ((own 1 (by decide)).2 (by omega)) (by omega),
      dead_term (fun e => by have := (own 2 (by decide)).1 e; omega)]
    omega
  · rw [dead_term (fun e => by have := (own 0 (by decide)).1 e; omega),
      dead_term (fun e => by have := (own 1 (by decide)).1 e; omega),
      live_term wall nb g hsym hm hv hst hk ((own 2 (by decide)).2 (by omega)) (by omega)]
    omega

theorem forall_lt_two (P : Nat → Prop) : (∀ j, j < 2 → P j) ↔ P 0 ∧ P 1 :=
  ⟨fun h => ⟨h 0 (by decide), h 1 (by decide)⟩, fun ⟨h0, h1⟩ j hj => by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption⟩

theorem forall_lt_three (P : Nat → Prop) : (∀ j, j < 3 → P j) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩, fun ⟨h0, h1, h2⟩ j hj => by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> assumption⟩

/-- **The published MLP computes `ptrStep`**, given exact attention: output coordinate `10 + k` is pointer `k`.
(The cell's old pointer value is erased, whatever it was.) -/
theorem mlp_is_ptrStep (m rest : V → Nat → Int) (v : V) (hb : Binary (cellVec wall nb m rest v))
    (k : Nat) (hk : k < 4) :
    step2 mazeMLP (cellVec wall nb m rest v) (10 + k) = 2 * ptrStep nb m v k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [mlp_ptrD _ hb]; simp [cellVec, ptrStep]
  · rw [mlp_ptrL _ hb]; simp [cellVec, ptrStep]
  · rw [mlp_ptrR _ hb]; simp [cellVec, ptrStep, forall_lt_two, and_assoc]
  · rw [mlp_ptrU _ hb]; simp [cellVec, ptrStep, forall_lt_three, and_assoc]

end VerifiedLoopedWSP
