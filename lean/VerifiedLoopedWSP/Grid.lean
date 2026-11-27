/-!
# Layer A: the abstract algorithm executed by the LoopedWSP maze transformer

The maze transformer of Elsayed et al. (2026) runs one step of a breadth-first "wave" from the goal per loop and
stores each visited cell's distance only modulo 3. This file proves, for an arbitrary graph (so in particular for
an `n × n` grid of any size `n`), that

* `wave_iff_reach`: after `t` loops a cell is visited iff it is reachable from the goal in at most `t` steps;
* `mod3_pointer`: for two adjacent visited cells, the mod-3 labels alone decide which one is one step closer to
  the goal, which is why a constant number of bits per cell suffices for every maze size.

Only core Lean is used (no Mathlib), so the file checks with the bare toolchain.

Nothing here mentions weights: Layer B proves that one loop of the published weights refines one `Visited` step
(empirically, `python/refinement_check.py` finds the network's visited set after loop `t` equal to
`Visited (t + 1)` on every maze tested), and Layer C composes the two by induction on the loop count.
-/

namespace VerifiedLoopedWSP

universe u

variable {V : Type u}

/-- `ReachIn adj ok g k v`: `v` can be reached from the goal `g` in at most `k` moves along `adj`, visiting only
cells satisfying `ok` (open cells). -/
inductive ReachIn (adj : V → V → Prop) (ok : V → Prop) (g : V) : Nat → V → Prop
  | base : ok g → ReachIn adj ok g 0 g
  | wait {k v} : ReachIn adj ok g k v → ReachIn adj ok g (k + 1) v
  | move {k u v} : ReachIn adj ok g k u → adj u v → ok v → ReachIn adj ok g (k + 1) v

/-- The wave after `t` loops, defined exactly as the transformer updates it: a cell becomes visited when it is
open and some neighbour was already visited. -/
def Visited (adj : V → V → Prop) (ok : V → Prop) (g : V) : Nat → V → Prop
  | 0, v => v = g ∧ ok g
  | t + 1, v => Visited adj ok g t v ∨ (ok v ∧ ∃ u, adj u v ∧ Visited adj ok g t u)

theorem wave_iff_reach (adj : V → V → Prop) (ok : V → Prop) (g : V) :
    ∀ t v, Visited adj ok g t v ↔ ReachIn adj ok g t v := by
  intro t
  induction t with
  | zero =>
    intro v
    constructor
    · rintro ⟨rfl, h⟩
      exact ReachIn.base h
    · intro h
      cases h with
      | base h => exact ⟨rfl, h⟩
  | succ t ih =>
    intro v
    constructor
    · rintro (h | ⟨hv, u, hu, hvis⟩)
      · exact ReachIn.wait ((ih v).1 h)
      · exact ReachIn.move ((ih u).1 hvis) hu hv
    · intro h
      cases h with
      | wait h => exact Or.inl ((ih v).2 h)
      | move h hu hv => exact Or.inr ⟨hv, _, hu, (ih _).2 h⟩

/-- Visited cells are open. -/
theorem visited_ok (adj : V → V → Prop) (ok : V → Prop) (g : V) :
    ∀ t v, Visited adj ok g t v → ok v := by
  intro t
  induction t with
  | zero => rintro v ⟨rfl, h⟩; exact h
  | succ t ih =>
    rintro v (h | ⟨hv, -⟩)
    · exact ih v h
    · exact hv

/-- The wave only grows: what is visited after `t` loops stays visited. This is why extra loops never undo the
answer (the "no overthinking" property reported by LoopedWSP), at the level of the abstract algorithm. -/
theorem visited_mono (adj : V → V → Prop) (ok : V → Prop) (g : V) :
    ∀ t v, Visited adj ok g t v → Visited adj ok g (t + 1) v :=
  fun _ _ h => Or.inl h

/-- **Distance modulo 3.** Adjacent cells have BFS distances that differ by at most one. Under that constraint the
residues mod 3 identify the neighbour that is exactly one step closer. This is the arithmetic fact behind the
transformer's constant-size state (three one-hot bits per cell). -/
theorem mod3_pointer (a b : Nat) (hab : a ≤ b + 1) (hba : b ≤ a + 1) :
    (a + 1) % 3 = b % 3 ↔ a + 1 = b := by
  omega

/-- The pointer rule as the network applies it: a neighbour `b` is "one step closer" to `a` exactly when
`b % 3 = (a + 2) % 3` (that is, `b ≡ a - 1`). -/
theorem mod3_closer (a b : Nat) (hab : a ≤ b + 1) (hba : b ≤ a + 1) :
    b % 3 = (a + 2) % 3 ↔ b + 1 = a := by
  omega

end VerifiedLoopedWSP
