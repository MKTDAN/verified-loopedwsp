import VerifiedLoopedWSP.Path

/-!
# The whole 35-coordinate state, one loop at a time (exact attention, exact arithmetic)

`stateVec` is a cell's residual-stream vector between loops: position `0 .. 3`, cell type `4 .. 6`, labels
`7 .. 9`, pointers `10 .. 13`, path `14`, and empty scratch `15 .. 34`. `attnVec` is what exact attention adds:
each head `k` copies five values of the cell it reads into scratch `15 + 5k .. 19 + 5k`. `net_step` proves that
the published MLP, applied to `stateVec + attnVec`, returns (twice) `stateVec` of the next loop, for **every
coordinate**. So one loop of the published block is exactly one step of (`modStep`, `ptrStep`, `pathStep`).
-/

namespace VerifiedLoopedWSP

universe u

theorem coef_zero (l : List (Nat × Int)) (o : Nat) (h : ∀ p ∈ l, p.1 ≠ o) : coef l o = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i, w⟩ := p
    have h1 : i ≠ o := h (i, w) List.mem_cons_self
    have h2 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp [coef, h1, h2]

theorem mlp2_zero (ns : List Neuron) (h : Nat → Int) (o : Nat) (hn : ∀ n ∈ ns, ∀ p ∈ n.outs, p.1 ≠ o) :
    mlp2 ns h o = 0 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have h1 := coef_zero n.outs o (hn n List.mem_cons_self)
    have h2 := ih (fun n' hn' => hn n' (List.mem_cons_of_mem _ hn'))
    simp [mlp2, h1, h2]

/-- The MLP only writes coordinates `7 .. 34`. -/
theorem mazeMLP_outs : ∀ n ∈ mazeMLP, ∀ p ∈ n.outs, 7 ≤ p.1 ∧ p.1 ≤ 34 := by decide

theorem mlp_untouched (h : Nat → Int) (o : Nat) (ho : o ≤ 6 ∨ 35 ≤ o) : step2 mazeMLP h o = 2 * h o := by
  have := mlp2_zero mazeMLP h o (fun n hn p hp => by have := mazeMLP_outs n hn p hp; omega)
  simp [step2, this]

variable {V : Type u}
variable (row col wall sflag gflag : V → Int) (nb : Nat → V → V)

/-- The 35-coordinate state of cell `v` between loops. -/
def stateVec (m p : V → Nat → Int) (path : V → Int) (v : V) (o : Nat) : Int :=
  if o = 0 then 1 else if o = 1 then row v else if o = 2 then col v
  else if o = 3 then row v * row v + col v * col v
  else if o = 4 then wall v else if o = 5 then sflag v else if o = 6 then gflag v
  else if 7 ≤ o ∧ o ≤ 9 then m v (o - 7)
  else if 10 ≤ o ∧ o ≤ 13 then p v (o - 10)
  else if o = 14 then path v else 0

/-- What exact attention adds to cell `v`: in scratch slot `15 + 5k + f`, the cell `nb k v` read by head `k`
contributes its label bit `f` (`f < 3`), its path bit (`f = 3`), or its pointer back towards `v`, direction
`3 - k` (`f = 4`). -/
def attnVec (m p : V → Nat → Int) (path : V → Int) (v : V) (o : Nat) : Int :=
  if 15 ≤ o ∧ o ≤ 34 then
    (if (o - 15) % 5 < 3 then m (nb ((o - 15) / 5) v) ((o - 15) % 5)
     else if (o - 15) % 5 = 3 then path (nb ((o - 15) / 5) v)
     else p (nb ((o - 15) / 5) v) (3 - (o - 15) / 5))
  else 0

/-- The state right after exact attention. -/
def postAttn (m p : V → Nat → Int) (path : V → Int) (v : V) (o : Nat) : Int :=
  stateVec row col wall sflag gflag m p path v o + attnVec nb m p path v o

/-- 0/1 hypotheses on the per-cell quantities. -/
structure Bits (m p : V → Nat → Int) (path : V → Int) : Prop where
  wall : ∀ x, 0 ≤ wall x ∧ wall x ≤ 1
  sflag : ∀ x, 0 ≤ sflag x ∧ sflag x ≤ 1
  gflag : ∀ x, 0 ≤ gflag x ∧ gflag x ≤ 1
  m : ∀ x j, j < 3 → 0 ≤ m x j ∧ m x j ≤ 1
  p : ∀ x j, j < 4 → 0 ≤ p x j ∧ p x j ≤ 1
  path : ∀ x, 0 ≤ path x ∧ path x ≤ 1

theorem postAttn_binary {m p : V → Nat → Int} {path : V → Int}
    (hb : Bits wall sflag gflag m p path) (v : V) :
    Binary (postAttn row col wall sflag gflag nb m p path v) := by
  intro i h1 h2
  simp only [postAttn, stateVec, attnVec]
  have e0 : i ≠ 0 := by omega
  have e1 : i ≠ 1 := by omega
  have e2 : i ≠ 2 := by omega
  have e3 : i ≠ 3 := by omega
  simp only [e0, e1, e2, e3, ite_false]
  by_cases h4 : i = 4
  · subst h4; simp; exact hb.wall v
  by_cases h5 : i = 5
  · subst h5; simp; exact hb.sflag v
  by_cases h6 : i = 6
  · subst h6; simp; exact hb.gflag v
  simp only [h4, h5, h6, ite_false]
  by_cases hm : 7 ≤ i ∧ i ≤ 9
  · have : ¬ (15 ≤ i ∧ i ≤ 34) := by omega
    simp only [hm, this, and_self, ite_true, ite_false, Int.add_zero]
    exact hb.m v (i - 7) (by omega)
  by_cases hp : 10 ≤ i ∧ i ≤ 13
  · have : ¬ (15 ≤ i ∧ i ≤ 34) := by omega
    simp only [hm, hp, this, and_self, ite_true, ite_false, Int.add_zero]
    exact hb.p v (i - 10) (by omega)
  by_cases h14 : i = 14
  · subst h14; simp; exact hb.path v
  have hs : 15 ≤ i ∧ i ≤ 34 := by omega
  simp only [hm, hp, h14, hs, and_self, ite_true, ite_false, Int.zero_add]
  split
  · exact hb.m _ _ (by assumption)
  · split
    · exact hb.path _
    · exact hb.p _ _ (by omega)

/-- **One loop of the published block, every coordinate.** With exact attention, the published MLP maps the
post-attention state to (twice) the next state: labels by `modStep`, pointers by `ptrStep`, path by `pathStep`,
cell type and position unchanged, scratch emptied. -/
theorem net_step {m p : V → Nat → Int} {path : V → Int} (hb : Bits wall sflag gflag m p path)
    (v : V) (o : Nat) :
    step2 mazeMLP (postAttn row col wall sflag gflag nb m p path v) o =
      2 * stateVec row col wall sflag gflag (modStep wall nb m) (fun x k => ptrStep nb m x k)
        (pathStep nb path p) v o := by
  have hbin := postAttn_binary row col wall sflag gflag nb hb v
  by_cases hlow : o ≤ 6 ∨ 35 ≤ o
  · rw [mlp_untouched _ o hlow]
    rcases hlow with h | h
    · rcases (by omega : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 ∨ o = 4 ∨ o = 5 ∨ o = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [postAttn, stateVec, attnVec]
    · have a : ¬ (15 ≤ o ∧ o ≤ 34) := by omega
      have b : ¬ (7 ≤ o ∧ o ≤ 9) := by omega
      have c : ¬ (10 ≤ o ∧ o ≤ 13) := by omega
      simp [postAttn, stateVec, attnVec, a, b, c, show o ≠ 0 by omega, show o ≠ 1 by omega,
        show o ≠ 2 by omega, show o ≠ 3 by omega, show o ≠ 4 by omega, show o ≠ 5 by omega,
        show o ≠ 6 by omega, show o ≠ 14 by omega]
  have hmid : 7 ≤ o ∧ o ≤ 34 := by omega
  by_cases hs : 15 ≤ o
  · rw [mlp_scratch_cleared _ o hs (by omega)]
    have b : ¬ (7 ≤ o ∧ o ≤ 9) := by omega
    have c : ¬ (10 ≤ o ∧ o ≤ 13) := by omega
    simp [stateVec, b, c, show o ≠ 0 by omega, show o ≠ 1 by omega,
      show o ≠ 2 by omega, show o ≠ 3 by omega, show o ≠ 4 by omega, show o ≠ 5 by omega,
      show o ≠ 6 by omega, show o ≠ 14 by omega]
  rcases (by omega : o = 7 ∨ o = 8 ∨ o = 9 ∨ o = 10 ∨ o = 11 ∨ o = 12 ∨ o = 13 ∨ o = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [mlp_m0 _ hbin]; simp [postAttn, stateVec, attnVec, modStep]
  · rw [mlp_m1 _ hbin]; simp [postAttn, stateVec, attnVec, modStep]
  · rw [mlp_m2 _ hbin]; simp [postAttn, stateVec, attnVec, modStep]
  · rw [mlp_ptrD _ hbin]; simp [postAttn, stateVec, attnVec, ptrStep]
  · rw [mlp_ptrL _ hbin]; simp [postAttn, stateVec, attnVec, ptrStep]
  · rw [mlp_ptrR _ hbin]; simp [postAttn, stateVec, attnVec, ptrStep, forall_lt_two, and_assoc]
  · rw [mlp_ptrU _ hbin]; simp [postAttn, stateVec, attnVec, ptrStep, forall_lt_three, and_assoc]
  · rw [mlp_path _ hbin]; simp [postAttn, stateVec, attnVec, pathStep, ind, JoinCond, Int.add_assoc]

end VerifiedLoopedWSP
