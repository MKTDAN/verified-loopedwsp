import VerifiedLoopedWSP.Grid
import VerifiedLoopedWSP.MlpSpec

/-!
# Layer B, part 2: one loop of the published MLP is one step of the mod-3 wave

`Grid.lean` defines the wave `Visited` on an arbitrary graph. Here the graph is the one the network sees: cell `v`
reads four cells `nb 0 v .. nb 3 v` (below, left, right, above; on the border a head reads `v` itself), and a cell
is open when its wall bit is `0`.

* `Label t v i`: `v` was first reached at a loop `s ≤ t` with `s % 3 = i`. This is what the network's three
  one-hot bits are meant to hold.
* `modStep`: the update of those bits, exactly as `MlpSpec.lean` proves the published MLP computes it.
* `wave_step`: if the bits encode `Label t`, then after `modStep` they encode `Label (t + 1)`.
* `mlp_is_modStep`: when attention delivers each neighbour's bits to its scratch slots, the published MLP
  computes `modStep`.

Together: with exact attention, one loop of the published block advances the wave by one step on every maze, of
every size. Whether attention is exact enough is a separate statement (the score gap is 100; see the paper).
-/

namespace VerifiedLoopedWSP

universe u

variable {V : Type u}

section Wave

variable (adj : V → V → Prop) (ok : V → Prop) (g : V)

theorem visited_mono_le {r t : Nat} {v : V} (h : r ≤ t) (hv : Visited adj ok g r v) :
    Visited adj ok g t v := by
  induction h with
  | refl => exact hv
  | step _ ih => exact Or.inl ih

/-- `v` is reached for the first time at loop `s`. -/
def FirstAt (s : Nat) (v : V) : Prop :=
  Visited adj ok g s v ∧ ∀ r, r < s → ¬ Visited adj ok g r v

theorem exists_first : ∀ t (v : V), Visited adj ok g t v → ∃ s, s ≤ t ∧ FirstAt adj ok g s v := by
  intro t
  induction t with
  | zero => exact fun v hv => ⟨0, Nat.le_refl 0, hv, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  | succ t ih =>
    intro v hv
    by_cases h : Visited adj ok g t v
    · obtain ⟨s, hs, hf⟩ := ih v h
      exact ⟨s, Nat.le_succ_of_le hs, hf⟩
    · exact ⟨t + 1, Nat.le_refl _, hv,
        fun r hr hr' => h (visited_mono_le adj ok g (Nat.le_of_lt_succ hr) hr')⟩

theorem first_unique {s s' : Nat} {v : V} (h : FirstAt adj ok g s v) (h' : FirstAt adj ok g s' v) :
    s = s' := by
  rcases Nat.lt_trichotomy s s' with hl | he | hl
  · exact absurd h.1 (h'.2 s hl)
  · exact he
  · exact absurd h'.1 (h.2 s' hl)

/-- **Frontier lemma.** If `v` is open and still unreached after loop `t`, every reached neighbour of `v` was
first reached exactly at loop `t`. This is what makes the mod-3 labels unambiguous. -/
theorem frontier_first {t s : Nat} {u v : V} (hadj : adj u v) (hok : ok v)
    (hv : ¬ Visited adj ok g t v) (hu : FirstAt adj ok g s u) (hs : s ≤ t) : s = t := by
  rcases Nat.lt_or_ge s t with hl | hl
  · exact absurd (visited_mono_le adj ok g hl (Or.inr ⟨hok, u, hadj, hu.1⟩)) hv
  · exact Nat.le_antisymm hs hl

/-- `v` was first reached at some loop `s ≤ t` with `s ≡ i (mod 3)`. -/
def Label (t : Nat) (v : V) (i : Nat) : Prop :=
  ∃ s, s ≤ t ∧ FirstAt adj ok g s v ∧ s % 3 = i

theorem label_visited {t i : Nat} {v : V} (h : Label adj ok g t v i) : Visited adj ok g t v := by
  obtain ⟨s, hs, hf, -⟩ := h
  exact visited_mono_le adj ok g hs hf.1

end Wave

section Network

variable (wall : V → Int) (nb : Nat → V → V) (g : V)

/-- The graph the network sees: `u` is adjacent to `v` when one of `v`'s four attention heads reads `u`. -/
def NbAdj (u v : V) : Prop := ∃ k, k < 4 ∧ nb k v = u

/-- A cell is open when its wall bit is `0`. -/
def Open (v : V) : Prop := wall v = 0

/-- The mod-3 bits after one loop, as `mlp_m0`, `mlp_m1`, `mlp_m2` state the published MLP computes them. -/
def modStep (m : V → Nat → Int) (v : V) (i : Nat) : Int :=
  m v i + if wall v = 0 ∧ m v 0 = 0 ∧ m v 1 = 0 ∧ m v 2 = 0 ∧
      (m (nb 0 v) ((i + 2) % 3) = 1 ∨ m (nb 1 v) ((i + 2) % 3) = 1 ∨
        m (nb 2 v) ((i + 2) % 3) = 1 ∨ m (nb 3 v) ((i + 2) % 3) = 1) then 1 else 0

/-- The bits `m` hold exactly the labels of the wave after `t` loops. -/
def Encodes (t : Nat) (m : V → Nat → Int) : Prop :=
  ∀ v i, i < 3 →
    (Label (NbAdj nb) (Open wall) g t v i → m v i = 1) ∧
    (¬ Label (NbAdj nb) (Open wall) g t v i → m v i = 0)

theorem encodes_one {t : Nat} {m : V → Nat → Int} (hm : Encodes wall nb g t m) {v : V} {i : Nat}
    (hi : i < 3) : m v i = 1 ↔ Label (NbAdj nb) (Open wall) g t v i := by
  constructor
  · intro h1
    by_cases hl : Label (NbAdj nb) (Open wall) g t v i
    · exact hl
    · have := (hm v i hi).2 hl; omega
  · exact (hm v i hi).1

/-- **Layer B, wave part.** One application of the update the published MLP computes turns the labels of the
wave after `t` loops into the labels after `t + 1` loops, on any graph and so on every maze of every size. -/
theorem wave_step {t : Nat} {m : V → Nat → Int} (hm : Encodes wall nb g t m) :
    Encodes wall nb g (t + 1) (modStep wall nb m) := by
  intro v i hi
  by_cases hvis : Visited (NbAdj nb) (Open wall) g t v
  · -- Already reached: the guard fails, the bits are kept, and the label does not change.
    obtain ⟨s, hs, hf⟩ := exists_first _ _ g t v hvis
    have hlab : ∀ j, Label (NbAdj nb) (Open wall) g (t + 1) v j ↔
        Label (NbAdj nb) (Open wall) g t v j := by
      intro j
      constructor
      · rintro ⟨s', -, hf', hj⟩
        exact ⟨s, hs, hf, (first_unique _ _ g hf hf') ▸ hj⟩
      · rintro ⟨s', hs', hf', hj⟩
        exact ⟨s', Nat.le_succ_of_le hs', hf', hj⟩
    have hown : m v (s % 3) = 1 := (hm v (s % 3) (Nat.mod_lt _ (by decide))).1 ⟨s, hs, hf, rfl⟩
    have hguard : ¬ (m v 0 = 0 ∧ m v 1 = 0 ∧ m v 2 = 0) := by
      intro ⟨h0, h1, h2⟩
      have : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
      rcases this with h | h | h <;> rw [h] at hown <;> omega
    have hstep : modStep wall nb m v i = m v i := by
      simp only [modStep]
      rw [ite_eq_right (fun hg => hguard ⟨hg.2.1, hg.2.2.1, hg.2.2.2.1⟩)]
      omega
    rw [hstep, hlab i]
    exact hm v i hi
  · -- Not yet reached: all bits are 0, and the cell gets label `i` iff it is open and some neighbour holds
    -- label `i - 1 (mod 3)`, which by the frontier lemma happens iff it is first reached at loop `t + 1`.
    have hzero : ∀ j, j < 3 → m v j = 0 :=
      fun j hj => (hm v j hj).2 (fun hl => hvis (label_visited _ _ g hl))
    have h0 := hzero 0 (by decide)
    have h1 := hzero 1 (by decide)
    have h2 := hzero 2 (by decide)
    have hp : (i + 2) % 3 < 3 := Nat.mod_lt _ (by decide)
    have key : Label (NbAdj nb) (Open wall) g (t + 1) v i ↔
        (wall v = 0 ∧ ∃ k, k < 4 ∧ Label (NbAdj nb) (Open wall) g t (nb k v) ((i + 2) % 3)) := by
      constructor
      · rintro ⟨s, hs, hf, hsi⟩
        have hst : s = t + 1 := by
          rcases Nat.lt_or_ge t s with h | h
          · omega
          · exact absurd (visited_mono_le _ _ g h hf.1) hvis
        subst hst
        rcases hf.1 with h | ⟨hok, u, ⟨k, hk, rfl⟩, hu⟩
        · exact absurd h hvis
        · obtain ⟨s', hs', hf'⟩ := exists_first _ _ g t _ hu
          have := frontier_first _ _ g ⟨k, hk, rfl⟩ hok hvis hf' hs'
          subst this
          exact ⟨hok, k, hk, s', Nat.le_refl _, hf', by omega⟩
      · rintro ⟨hok, k, hk, s', hs', hf', hs'i⟩
        have := frontier_first _ _ g ⟨k, hk, rfl⟩ hok hvis hf' hs'
        subst this
        refine ⟨s' + 1, Nat.le_refl _, ⟨Or.inr ⟨hok, nb k v, ⟨k, hk, rfl⟩, hf'.1⟩, ?_⟩, by omega⟩
        intro r hr hrv
        exact hvis (visited_mono_le _ _ g (Nat.le_of_lt_succ hr) hrv)
    have hnb : (m (nb 0 v) ((i + 2) % 3) = 1 ∨ m (nb 1 v) ((i + 2) % 3) = 1 ∨
        m (nb 2 v) ((i + 2) % 3) = 1 ∨ m (nb 3 v) ((i + 2) % 3) = 1) ↔
        ∃ k, k < 4 ∧ Label (NbAdj nb) (Open wall) g t (nb k v) ((i + 2) % 3) := by
      simp only [encodes_one wall nb g hm hp]
      constructor
      · rintro (h | h | h | h)
        · exact ⟨0, by decide, h⟩
        · exact ⟨1, by decide, h⟩
        · exact ⟨2, by decide, h⟩
        · exact ⟨3, by decide, h⟩
      · rintro ⟨k, hk, h⟩
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    have hmi : m v i = 0 := hzero i hi
    simp only [modStep, hmi, h0, h1, h2, true_and, Int.zero_add]
    constructor
    · intro hl
      rw [ite_eq_left ⟨(key.1 hl).1, hnb.2 (key.1 hl).2⟩]
    · intro hl
      rw [ite_eq_right (fun hg => hl (key.2 ⟨hg.1, hnb.1 hg.2⟩))]

/-- The residual-stream vector of cell `v` right after **exact** attention: the wall bit, the cell's own mod-3
bits, and in scratch slot `15 + 5k + f` (`f < 3`) the mod-3 bit `f` of neighbour `nb k v`. The remaining
coordinates (pointer, path, the other scratch slots) are left to `rest`. -/
def cellVec (m rest : V → Nat → Int) (v : V) (o : Nat) : Int :=
  if o = 4 then wall v
  else if 7 ≤ o ∧ o ≤ 9 then m v (o - 7)
  else if 15 ≤ o ∧ o ≤ 34 ∧ (o - 15) % 5 < 3 then m (nb ((o - 15) / 5) v) ((o - 15) % 5)
  else rest v o

/-- **The published MLP computes `modStep`**, given exact attention. -/
theorem mlp_is_modStep (m rest : V → Nat → Int) (v : V) (hb : Binary (cellVec wall nb m rest v))
    (i : Nat) (hi : i < 3) :
    step2 mazeMLP (cellVec wall nb m rest v) (7 + i) = 2 * modStep wall nb m v i := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · rw [mlp_m0 _ hb]; simp [cellVec, modStep]
  · rw [mlp_m1 _ hb]; simp [cellVec, modStep]
  · rw [mlp_m2 _ hb]; simp [cellVec, modStep]

end Network

end VerifiedLoopedWSP
