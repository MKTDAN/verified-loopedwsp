import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.SplitIfs
import VerifiedLoopedWSP.Path

/-!
# The `n × n` grid, and why `2 n²` loops suffice

* `first_lt_card`: on a finite graph, a cell first reached at loop `d` has `d < |V|`. Each loop before `d` adds
  at least one cell; a loop that adds none would freeze the wave forever.
* `gridNb n`: the four cells the attention heads read on an `n × n` grid, namely below, left, right and above,
  or the cell itself when that would leave the grid. This is the winner of `attention_gap`, see
  `winner_is_neighbour_or_self`. `gridNb` satisfies the three facts `path_correct` needs (`grid_symm`,
  `grid_opp`, `grid_inj`).
* `grid_path_correct`: on an `n × n` maze whose start is reachable, after the `2 n²` loops that LoopedWSP runs,
  the path is exactly a shortest path from the start to the goal.
-/

namespace VerifiedLoopedWSP

universe u

section Count

variable {V : Type u} (adj : V → V → Prop) (ok : V → Prop) (g : V)

theorem visited_stable {t : Nat} (h : ∀ x, Visited adj ok g (t + 1) x ↔ Visited adj ok g t x) :
    ∀ r, t ≤ r → ∀ x, Visited adj ok g r x ↔ Visited adj ok g t x := by
  intro r hr
  induction hr with
  | refl => exact fun _ => Iff.rfl
  | @step r _ ih =>
    intro x
    rw [← h x]
    show Visited adj ok g r x ∨ (ok x ∧ ∃ u, adj u x ∧ Visited adj ok g r u) ↔
      Visited adj ok g t x ∨ (ok x ∧ ∃ u, adj u x ∧ Visited adj ok g t u)
    simp only [ih]

theorem visited_goal_ok : ∀ t (v : V), Visited adj ok g t v → ok g := by
  intro t
  induction t with
  | zero => exact fun v h => h.2
  | succ t ih => rintro v (h | ⟨-, u, -, hu⟩)
                 · exact ih v h
                 · exact ih u hu

variable [Fintype V]

open Classical in
/-- On a finite graph, a cell first reached at loop `d` has `d < |V|`. -/
theorem first_lt_card {d : Nat} {v : V} (hf : FirstAt adj ok g d v) : d < Fintype.card V := by
  classical
  let A : Nat → Finset V := fun t => Finset.univ.filter (fun x => Visited adj ok g t x)
  have grow : ∀ t, t ≤ d → t + 1 ≤ (A t).card := by
    intro t
    induction t with
    | zero =>
      intro _
      have hg : g ∈ A 0 := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨rfl, visited_goal_ok adj ok g d v hf.1⟩
      exact Finset.card_pos.mpr ⟨g, hg⟩
    | succ t ih =>
      intro ht
      have hsub : A t ⊂ A (t + 1) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact Or.inl hx
        · have hiff : ∀ x, Visited adj ok g (t + 1) x ↔ Visited adj ok g t x := fun x => by
            have := congrArg (x ∈ ·) heq
            simpa [A] using this.symm
          have := (visited_stable adj ok g hiff d (by omega) v).1 hf.1
          exact hf.2 t (by omega) this
      have := Finset.card_lt_card hsub
      have := ih (by omega)
      omega
  have := grow d (Nat.le_refl d)
  have := Finset.card_le_univ (A d)
  omega

end Count

/-- The cell each of the four heads reads on an `n × n` grid: below, left, right, above, or the cell itself at
the border. -/
def gridNb (n : Nat) : Nat → Fin n × Fin n → Fin n × Fin n
  | 0, (r, c) => if h : r.val + 1 < n then (⟨r.val + 1, h⟩, c) else (r, c)
  | 1, (r, c) => if h : 0 < c.val then (r, ⟨c.val - 1, by have := c.isLt; omega⟩) else (r, c)
  | 2, (r, c) => if h : c.val + 1 < n then (r, ⟨c.val + 1, h⟩) else (r, c)
  | 3, (r, c) => if h : 0 < r.val then (⟨r.val - 1, by have := r.isLt; omega⟩, c) else (r, c)
  | _, v => v

theorem grid_cases (k : Nat) (hk : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega

theorem grid_symm (n : Nat) : NbSymm (gridNb n) := by
  intro k ⟨r, c⟩ hk
  rcases grid_cases k hk with rfl | rfl | rfl | rfl
  · by_cases h : r.val + 1 < n
    · refine ⟨3, by decide, ?_⟩; simp [gridNb, h]
    · refine ⟨0, by decide, ?_⟩; simp [gridNb, h]
  · by_cases h : 0 < c.val
    · refine ⟨2, by decide, ?_⟩
      have : c.val - 1 + 1 < n := by have := c.isLt; omega
      simp [gridNb, h, this, Fin.ext_iff]; omega
    · refine ⟨1, by decide, ?_⟩; simp [gridNb, h]
  · by_cases h : c.val + 1 < n
    · refine ⟨1, by decide, ?_⟩; simp [gridNb, h]
    · refine ⟨2, by decide, ?_⟩; simp [gridNb, h]
  · by_cases h : 0 < r.val
    · refine ⟨0, by decide, ?_⟩
      have : r.val - 1 + 1 < n := by have := r.isLt; omega
      simp [gridNb, h, this, Fin.ext_iff]; omega
    · refine ⟨3, by decide, ?_⟩; simp [gridNb, h]

theorem grid_opp (n : Nat) :
    ∀ k v, k < 4 → gridNb n k v ≠ v → gridNb n (3 - k) (gridNb n k v) = v := by
  intro k ⟨r, c⟩ hk hne
  rcases grid_cases k hk with rfl | rfl | rfl | rfl
  · by_cases h : r.val + 1 < n
    · simp [gridNb, h]
    · simp [gridNb, h] at hne
  · by_cases h : 0 < c.val
    · have : c.val - 1 + 1 < n := by have := c.isLt; omega
      simp [gridNb, h, this, Fin.ext_iff]; omega
    · simp [gridNb, h] at hne
  · by_cases h : c.val + 1 < n
    · simp [gridNb, h]
    · simp [gridNb, h] at hne
  · by_cases h : 0 < r.val
    · have : r.val - 1 + 1 < n := by have := r.isLt; omega
      simp [gridNb, h, this, Fin.ext_iff]; omega
    · simp [gridNb, h] at hne

theorem grid_inj (n : Nat) :
    ∀ a b v, a < 4 → b < 4 → gridNb n a v = gridNb n b v → gridNb n a v ≠ v → a = b := by
  intro a b ⟨r, c⟩ ha hb heq hne
  rcases grid_cases a ha with rfl | rfl | rfl | rfl <;>
  rcases grid_cases b hb with rfl | rfl | rfl | rfl <;>
  first
  | rfl
  | (exfalso
     simp only [gridNb] at heq hne
     split_ifs at heq hne <;> simp only [Prod.ext_iff, Fin.ext_iff, ne_eq, not_and, and_true, true_and,
       not_true_eq_false, imp_false] at heq hne <;> omega)

/-- **Main theorem, idealized network.** On an `n × n` maze (cells `Fin n × Fin n`, wall bits `wall`, goal `g`,
start `S`) whose start is reachable, run the three updates the published MLP computes, with each head reading the
cell `attention_gap` selects. After the `2 n²` loops LoopedWSP uses, the cells on the path are exactly a chain from
`S` to `g` of `d` adjacent steps, where `d` is the start's distance to the goal. That chain is a shortest path. -/
theorem grid_path_correct (n : Nat) (wall : Fin n × Fin n → Int) (g S : Fin n × Fin n)
    (m0 : Fin n × Fin n → Nat → Int) (h0 : Encodes wall (gridNb n) g 0 m0)
    {d : Nat} (hS : FirstAt (NbAdj (gridNb n)) (Open wall) g d S) (v : Fin n × Fin n) :
    (pathSeq wall (gridNb n) S m0 (2 * n * n) v = 1 ↔ ∃ i, Chain wall (gridNb n) g S i v) ∧
    (pathSeq wall (gridNb n) S m0 (2 * n * n) v = 0 ∨ pathSeq wall (gridNb n) S m0 (2 * n * n) v = 1) := by
  have hd := first_lt_card _ _ g hS
  simp only [Fintype.card_prod, Fintype.card_fin] at hd
  have hT : 2 * d + 1 ≤ 2 * n * n := by
    rw [Nat.mul_assoc]
    generalize n * n = N at hd ⊢
    omega
  exact path_correct wall (gridNb n) g m0 S (grid_symm n) h0 (grid_opp n) (grid_inj n) hS hT v

end VerifiedLoopedWSP
