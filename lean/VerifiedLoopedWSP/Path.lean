import VerifiedLoopedWSP.Pointer

/-!
# Layer B/C, part 6: path tracing over many loops

The state of every cell evolves by the three updates the published MLP computes (`modStep`, `ptrStep`, and the
path rule of `mlp_path`), assuming exact attention. Starting from the embedding (only the goal labelled, only the
start on the path, no pointers), `path_correct` proves:

> if the start is first reached at loop `d`, then after any `T ≥ 2d + 1` loops the cells on the path are exactly
> the cells of `Chain`, the walk from the start that follows the pointers.

The chain is a shortest path. It starts at the start (`Chain.start`), each step moves to an adjacent cell one
step closer to the goal (`chain_first`), it reaches the goal after exactly `d` steps (`chain_end`), and it has
exactly one cell at each index (`chain_unique`, `chain_exists`).

Grid facts used (all true for the four heads D L R U of an `n × n` grid, where a head that would leave the grid
reads the cell itself):
* `NbSymm`: if `v` reads `u`, then `u` reads `v`;
* `hopp`: the head opposite to `k` (`3 - k`) of `nb k v` reads `v` back, unless `nb k v = v`;
* `hinj`: two different heads of a cell never read the same other cell.
-/

namespace VerifiedLoopedWSP

universe u

variable {V : Type u}

section Defs

variable (wall : V → Int) (nb : Nat → V → V)

/-- The mod-3 bits after `t` loops. -/
def mSeq (m0 : V → Nat → Int) : Nat → V → Nat → Int
  | 0 => m0
  | t + 1 => modStep wall nb (mSeq m0 t)

/-- The pointer bits after `t` loops (the embedding sets none). -/
def pSeq (m0 : V → Nat → Int) : Nat → V → Nat → Int
  | 0 => fun _ _ => 0
  | t + 1 => fun v k => ptrStep nb (mSeq wall nb m0 t) v k

/-- `v` joins the path through head `k`: it is off the path, the neighbour that head `k` reads is on it, and that
neighbour's pointer in the opposite direction `3 - k` is set (attention head `k` copies exactly that bit into
scratch slot `19 + 5k`). -/
def JoinCond (path : V → Int) (ptr : V → Nat → Int) (v : V) (k : Nat) : Prop :=
  path v = 0 ∧ path (nb k v) = 1 ∧ ptr (nb k v) (3 - k) = 1

instance (path : V → Int) (ptr : V → Nat → Int) (v : V) (k : Nat) :
    Decidable (JoinCond nb path ptr v k) := by
  unfold JoinCond; infer_instance

/-- Indicator. -/
def ind (p : Prop) [Decidable p] : Int := if p then 1 else 0

/-- The path update, as `mlp_path` states the published MLP computes it. -/
def pathStep (path : V → Int) (ptr : V → Nat → Int) (v : V) : Int :=
  path v + (ind (JoinCond nb path ptr v 0) + ind (JoinCond nb path ptr v 1) +
    ind (JoinCond nb path ptr v 2) + ind (JoinCond nb path ptr v 3))

/-- The path bits after `t` loops (the embedding marks only the start `S`). -/
def pathSeq [DecidableEq V] (S : V) (m0 : V → Nat → Int) : Nat → V → Int
  | 0 => fun v => if v = S then 1 else 0
  | t + 1 => pathStep nb (pathSeq S m0 t) (pSeq wall nb m0 t)

end Defs

theorem four_ind (C : Nat → Prop) [DecidablePred C]
    (h : ∀ a b, a < 4 → b < 4 → a ≠ b → C a → ¬ C b) :
    (ind (C 0) + ind (C 1) + ind (C 2) + ind (C 3) = 0 ∧ ∀ k, k < 4 → ¬ C k) ∨
    (ind (C 0) + ind (C 1) + ind (C 2) + ind (C 3) = 1 ∧ ∃ k, k < 4 ∧ C k) := by
  by_cases c0 : C 0
  · have n1 := h 0 1 (by decide) (by decide) (by decide) c0
    have n2 := h 0 2 (by decide) (by decide) (by decide) c0
    have n3 := h 0 3 (by decide) (by decide) (by decide) c0
    exact Or.inr ⟨by simp [ind, c0, n1, n2, n3], 0, by decide, c0⟩
  by_cases c1 : C 1
  · have n2 := h 1 2 (by decide) (by decide) (by decide) c1
    have n3 := h 1 3 (by decide) (by decide) (by decide) c1
    exact Or.inr ⟨by simp [ind, c0, c1, n2, n3], 1, by decide, c1⟩
  by_cases c2 : C 2
  · have n3 := h 2 3 (by decide) (by decide) (by decide) c2
    exact Or.inr ⟨by simp [ind, c0, c1, c2, n3], 2, by decide, c2⟩
  by_cases c3 : C 3
  · exact Or.inr ⟨by simp [ind, c0, c1, c2, c3], 3, by decide, c3⟩
  refine Or.inl ⟨by simp [ind, c0, c1, c2, c3], fun k hk => ?_⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> assumption

section Main

variable (wall : V → Int) (nb : Nat → V → V) (g : V) (m0 : V → Nat → Int)

theorem mSeq_encodes (h0 : Encodes wall nb g 0 m0) (t : Nat) : Encodes wall nb g t (mSeq wall nb m0 t) := by
  induction t with
  | zero => exact h0
  | succ t ih => exact wave_step wall nb g ih

/-- A set pointer belongs to a reached cell and points at its first closer neighbour. -/
theorem ptr_one (hsym : NbSymm nb) (h0 : Encodes wall nb g 0 m0) {t k : Nat} {u : V} (hk : k < 4)
    (h : pSeq wall nb m0 t u k = 1) :
    ∃ s, s + 1 ≤ t ∧ FirstAt (NbAdj nb) (Open wall) g s u ∧ FirstCloser wall nb g s u k := by
  classical
  cases t with
  | zero => simp [pSeq] at h
  | succ t =>
    have hm := mSeq_encodes wall nb g m0 h0 t
    by_cases hv : Visited (NbAdj nb) (Open wall) g t u
    · obtain ⟨s, hs, hf⟩ := exists_first _ _ g t u hv
      have hp := ptr_correct wall nb g hsym hm hf hs hk
      simp only [pSeq] at h
      rw [hp] at h
      by_cases hc : FirstCloser wall nb g s u k
      · exact ⟨s, by omega, hf, hc⟩
      · simp [hc] at h
    · have hz : ∀ i, i < 3 → mSeq wall nb m0 t u i = 0 :=
        fun i hi => (hm u i hi).2 (fun hl => hv (label_visited _ _ g hl))
      simp only [pSeq, ptrStep, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)] at h
      simp at h

/-- Once a cell has been reached, from the next loop on its pointer at its first closer neighbour is set. -/
theorem ptr_at (hsym : NbSymm nb) (h0 : Encodes wall nb g 0 m0) {t s k : Nat} {u : V} (hk : k < 4)
    (hf : FirstAt (NbAdj nb) (Open wall) g s u) (hst : s + 1 ≤ t) (hc : FirstCloser wall nb g s u k) :
    pSeq wall nb m0 t u k = 1 := by
  classical
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hm := mSeq_encodes wall nb g m0 h0 t'
  simp only [pSeq]
  rw [ptr_correct wall nb g hsym hm hf (by omega) hk]
  simp [hc]

/-- `w` is where the pointer of `u` points. -/
def Next (u w : V) : Prop :=
  ∃ s k, k < 4 ∧ FirstAt (NbAdj nb) (Open wall) g s u ∧ FirstCloser wall nb g s u k ∧ nb k u = w

theorem closer_unique {s k k' : Nat} {u : V} (hc : FirstCloser wall nb g s u k)
    (hc' : FirstCloser wall nb g s u k') : k = k' := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · exact absurd hc.2.1 (hc'.2.2 k h)
  · exact h
  · exact absurd hc'.2.1 (hc.2.2 k' h)

theorem next_functional {u w w' : V} (h : Next wall nb g u w) (h' : Next wall nb g u w') : w = w' := by
  obtain ⟨s, k, -, hf, hc, rfl⟩ := h
  obtain ⟨s', k', -, hf', hc', rfl⟩ := h'
  have := first_unique _ _ g hf hf'
  subst this
  rw [closer_unique wall nb g hc hc']

theorem next_first {s : Nat} {u w : V} (h : Next wall nb g u w) (hf : FirstAt (NbAdj nb) (Open wall) g s u) :
    1 ≤ s ∧ FirstAt (NbAdj nb) (Open wall) g (s - 1) w := by
  obtain ⟨s', k, -, hf', hc, rfl⟩ := h
  have := first_unique _ _ g hf hf'
  subst this
  exact ⟨hc.1, hc.2.1⟩

/-- An open cell first reached at `s ≥ 1` has a neighbour first reached at `s - 1`. -/
theorem exists_closer {s : Nat} {u : V} (hf : FirstAt (NbAdj nb) (Open wall) g s u) (h1 : 1 ≤ s) :
    ∃ k, k < 4 ∧ FirstAt (NbAdj nb) (Open wall) g (s - 1) (nb k u) := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hnot : ¬ Visited (NbAdj nb) (Open wall) g s' u := hf.2 s' (Nat.lt_succ_self s')
  rcases hf.1 with h | ⟨hok, w, ⟨k, hk, rfl⟩, hw⟩
  · exact absurd h hnot
  · obtain ⟨s'', hs'', hf''⟩ := exists_first _ _ g s' _ hw
    have := frontier_first _ _ g ⟨k, hk, rfl⟩ hok hnot hf'' hs''
    subst this
    exact ⟨k, hk, hf''⟩

theorem exists_first_closer {s : Nat} {u : V} (hf : FirstAt (NbAdj nb) (Open wall) g s u) (h1 : 1 ≤ s) :
    ∃ k, k < 4 ∧ FirstCloser wall nb g s u k := by
  obtain ⟨k0, hk0, hp0⟩ := exists_closer wall nb g hf h1
  by_cases p0 : FirstAt (NbAdj nb) (Open wall) g (s - 1) (nb 0 u)
  · exact ⟨0, by decide, h1, p0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  by_cases p1 : FirstAt (NbAdj nb) (Open wall) g (s - 1) (nb 1 u)
  · exact ⟨1, by decide, h1, p1, fun j hj => by rw [show j = 0 by omega]; exact p0⟩
  by_cases p2 : FirstAt (NbAdj nb) (Open wall) g (s - 1) (nb 2 u)
  · exact ⟨2, by decide, h1, p2, fun j hj => by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption⟩
  by_cases p3 : FirstAt (NbAdj nb) (Open wall) g (s - 1) (nb 3 u)
  · exact ⟨3, by decide, h1, p3, fun j hj => by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> assumption⟩
  exfalso
  rcases (by omega : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 ∨ k0 = 3) with rfl | rfl | rfl | rfl <;> contradiction

variable (S : V)

/-- The walk from the start that follows the pointers: `Chain i v` means `v` is its `i`-th cell. -/
inductive Chain : Nat → V → Prop
  | start : Chain 0 S
  | step {i : Nat} {u w : V} : Chain i u → Next wall nb g u w → Chain (i + 1) w

variable {d : Nat}

/-- The `i`-th chain cell is first reached at loop `d - i`: one step closer to the goal per step. -/
theorem chain_first (hS : FirstAt (NbAdj nb) (Open wall) g d S) {i : Nat} {v : V}
    (h : Chain wall nb g S i v) : i ≤ d ∧ FirstAt (NbAdj nb) (Open wall) g (d - i) v := by
  induction h with
  | start => exact ⟨Nat.zero_le _, by simpa using hS⟩
  | @step i u w _ hn ih =>
    obtain ⟨hi, hf⟩ := ih
    obtain ⟨h1, hf'⟩ := next_first wall nb g hn hf
    exact ⟨by omega, by rw [show d - (i + 1) = d - i - 1 by omega]; exact hf'⟩

theorem chain_unique {i : Nat} {a b : V} (ha : Chain wall nb g S i a) (hb : Chain wall nb g S i b) :
    a = b := by
  induction ha generalizing b with
  | start => cases hb; rfl
  | step _ hn ih =>
    cases hb with
    | step hb' hn' => exact next_functional wall nb g hn ((ih hb') ▸ hn')

theorem chain_exists (hS : FirstAt (NbAdj nb) (Open wall) g d S) :
    ∀ i, i ≤ d → ∃ v, Chain wall nb g S i v := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨S, Chain.start⟩
  | succ i ih =>
    intro hi
    obtain ⟨u, hu⟩ := ih (by omega)
    obtain ⟨-, hf⟩ := chain_first wall nb g S hS hu
    obtain ⟨k, hk, hc⟩ := exists_first_closer wall nb g hf (by omega)
    exact ⟨nb k u, Chain.step hu ⟨d - i, k, hk, hf, hc, rfl⟩⟩

/-- The chain ends at the goal after exactly `d` steps. -/
theorem chain_end (hS : FirstAt (NbAdj nb) (Open wall) g d S) {v : V} (h : Chain wall nb g S d v) :
    v = g := by
  have hf := (chain_first wall nb g S hS h).2
  rw [Nat.sub_self] at hf
  exact hf.1.1

/-- Consecutive chain cells are adjacent: the next one is read by one of the four heads. -/
theorem chain_adjacent {i : Nat} {u w : V} (hu : Chain wall nb g S i u) (hw : Chain wall nb g S (i + 1) w) :
    ∃ k, k < 4 ∧ nb k u = w := by
  cases hw with
  | step hu' hn =>
    obtain ⟨s, k, hk, -, -, rfl⟩ := hn
    exact ⟨k, hk, by rw [chain_unique wall nb g S hu hu']⟩

variable [DecidableEq V]

/-- The path bits are `0/1` and only chain cells are on the path. -/
def Sound (t : Nat) : Prop :=
  ∀ v, (pathSeq wall nb S m0 t v = 0 ∨ pathSeq wall nb S m0 t v = 1) ∧
    (pathSeq wall nb S m0 t v = 1 → ∃ i, Chain wall nb g S i v)

theorem join_next (hsym : NbSymm nb) (h0 : Encodes wall nb g 0 m0)
    (hopp : ∀ k v, k < 4 → nb k v ≠ v → nb (3 - k) (nb k v) = v)
    {t : Nat} (hs : Sound wall nb g m0 S t) {v : V} {k : Nat} (hk : k < 4)
    (hc : JoinCond nb (pathSeq wall nb S m0 t) (pSeq wall nb m0 t) v k) :
    Next wall nb g (nb k v) v ∧ ∃ i, Chain wall nb g S i (nb k v) := by
  obtain ⟨hv0, hu1, hp⟩ := hc
  obtain ⟨s, -, hf, hcl⟩ := ptr_one wall nb g m0 hsym h0 (by omega : 3 - k < 4) hp
  have huv : nb k v ≠ v := fun e => by rw [e] at hu1; omega
  exact ⟨⟨s, 3 - k, by omega, hf, hcl, hopp k v hk huv⟩, (hs (nb k v)).2 hu1⟩

theorem join_excl (hsym : NbSymm nb) (h0 : Encodes wall nb g 0 m0)
    (hopp : ∀ k v, k < 4 → nb k v ≠ v → nb (3 - k) (nb k v) = v)
    (hinj : ∀ a b v, a < 4 → b < 4 → nb a v = nb b v → nb a v ≠ v → a = b)
    (hS : FirstAt (NbAdj nb) (Open wall) g d S)
    {t : Nat} (hs : Sound wall nb g m0 S t) (v : V) :
    ∀ a b, a < 4 → b < 4 → a ≠ b →
      JoinCond nb (pathSeq wall nb S m0 t) (pSeq wall nb m0 t) v a →
      ¬ JoinCond nb (pathSeq wall nb S m0 t) (pSeq wall nb m0 t) v b := by
  intro a b ha hb hab hca hcb
  obtain ⟨hna, ia, hia⟩ := join_next wall nb g m0 S hsym h0 hopp hs ha hca
  obtain ⟨hnb, ib, hib⟩ := join_next wall nb g m0 S hsym h0 hopp hs hb hcb
  obtain ⟨hia', hfa⟩ := chain_first wall nb g S hS hia
  obtain ⟨hib', hfb⟩ := chain_first wall nb g S hS hib
  obtain ⟨h1a, hva⟩ := next_first wall nb g hna hfa
  obtain ⟨h1b, hvb⟩ := next_first wall nb g hnb hfb
  have := first_unique _ _ g hva hvb
  have hiab : ia = ib := by omega
  subst hiab
  have heq := chain_unique wall nb g S hia hib
  have hne : nb a v ≠ v := fun e => by
    have h1 := hca.2.1; have h2 := hca.1; rw [e] at h1; omega
  exact hab (hinj a b v ha hb heq hne)

theorem path_sound (hsym : NbSymm nb) (h0 : Encodes wall nb g 0 m0)
    (hopp : ∀ k v, k < 4 → nb k v ≠ v → nb (3 - k) (nb k v) = v)
    (hinj : ∀ a b v, a < 4 → b < 4 → nb a v = nb b v → nb a v ≠ v → a = b)
    (hS : FirstAt (NbAdj nb) (Open wall) g d S) : ∀ t, Sound wall nb g m0 S t := by
  intro t
  induction t with
  | zero =>
    intro v
    by_cases hv : v = S
    · subst hv
      exact ⟨Or.inr (by simp [pathSeq]), fun _ => ⟨0, Chain.start⟩⟩
    · exact ⟨Or.inl (by simp [pathSeq, hv]), fun h => by simp [pathSeq, hv] at h⟩
  | succ t ih =>
    intro v
    have hx := four_ind (fun k => JoinCond nb (pathSeq wall nb S m0 t) (pSeq wall nb m0 t) v k)
      (join_excl wall nb g m0 S hsym h0 hopp hinj hS ih v)
    simp only [pathSeq, pathStep]
    rcases (ih v).1 with h | h
    · rcases hx with ⟨hsum, -⟩ | ⟨hsum, k, hk, hc⟩
      · rw [hsum, h]; exact ⟨Or.inl rfl, fun h' => absurd h' (by decide)⟩
      · rw [hsum, h]
        obtain ⟨hn, i, hi⟩ := join_next wall nb g m0 S hsym h0 hopp ih hk hc
        exact ⟨Or.inr rfl, fun _ => ⟨i + 1, Chain.step hi hn⟩⟩
    · have hz : ∀ k, ¬ JoinCond nb (pathSeq wall nb S m0 t) (pSeq wall nb m0 t) v k :=
        fun k hc => by have := hc.1; omega
      simp only [ind, hz, ite_false, h]
      exact ⟨Or.inr rfl, fun _ => (ih v).2 h⟩

theorem path_mono {t : Nat} {v : V} (h : pathSeq wall nb S m0 t v = 1) :
    pathSeq wall nb S m0 (t + 1) v = 1 := by
  have hz : ∀ k, ¬ JoinCond nb (pathSeq wall nb S m0 t) (pSeq wall nb m0 t) v k :=
    fun k hc => by have := hc.1; omega
  simp only [pathSeq, pathStep, ind, hz, ite_false, h]
  rfl

theorem path_mono_le {t t' : Nat} {v : V} (hle : t ≤ t') (h : pathSeq wall nb S m0 t v = 1) :
    pathSeq wall nb S m0 t' v = 1 := by
  induction hle with
  | refl => exact h
  | step _ ih => exact path_mono wall nb m0 S ih

/-- Every chain cell `i` is on the path from loop `d + 1 + i` on. -/
theorem path_complete (hsym : NbSymm nb) (h0 : Encodes wall nb g 0 m0)
    (hopp : ∀ k v, k < 4 → nb k v ≠ v → nb (3 - k) (nb k v) = v)
    (hinj : ∀ a b v, a < 4 → b < 4 → nb a v = nb b v → nb a v ≠ v → a = b)
    (hS : FirstAt (NbAdj nb) (Open wall) g d S) {i : Nat} {v : V} (h : Chain wall nb g S i v) :
    ∀ t, d + 1 + i ≤ t → pathSeq wall nb S m0 t v = 1 := by
  induction h with
  | start =>
    intro t _
    exact path_mono_le wall nb m0 S (Nat.zero_le t) (by simp [pathSeq])
  | @step i u w hcu hn ih =>
    intro t ht
    apply path_mono_le wall nb m0 S (show d + 1 + i + 1 ≤ t by omega)
    have hu := ih (d + 1 + i) (Nat.le_refl _)
    have hsound := path_sound wall nb g m0 S hsym h0 hopp hinj hS
    rcases ((hsound (d + 1 + i)) w).1 with h0w | h1w
    · obtain ⟨hid, hfu⟩ := chain_first wall nb g S hS hcu
      obtain ⟨s, k', hk', hfu', hcl, rfl⟩ := hn
      have hs := first_unique _ _ g hfu hfu'
      subst hs
      obtain ⟨k'', hk'', hback⟩ := hsym k' u hk'
      have huw : u ≠ nb k' u := fun e => by
        have h2 := hcl.2.1
        rw [← e] at h2
        have := first_unique _ _ g hfu h2
        have := hcl.1
        omega
      have hne : nb k'' (nb k' u) ≠ nb k' u := by rw [hback]; exact huw
      have hop := hopp k'' (nb k' u) hk'' hne
      rw [hback] at hop
      have hdir : 3 - k'' = k' := hinj (3 - k'') k' u (by omega) hk' hop (by rw [hop]; exact huw.symm)
      have hptr := ptr_at wall nb g m0 hsym h0 (t := d + 1 + i) hk' hfu' (by omega) hcl
      have hc : JoinCond nb (pathSeq wall nb S m0 (d + 1 + i)) (pSeq wall nb m0 (d + 1 + i)) (nb k' u) k'' :=
        ⟨h0w, by rw [hback]; exact hu, by rw [hback, hdir]; exact hptr⟩
      have hx := four_ind (fun k => JoinCond nb (pathSeq wall nb S m0 (d + 1 + i))
        (pSeq wall nb m0 (d + 1 + i)) (nb k' u) k)
        (join_excl wall nb g m0 S hsym h0 hopp hinj hS (hsound _) (nb k' u))
      show pathStep nb _ _ _ = 1
      simp only [pathStep]
      rcases hx with ⟨-, hnone⟩ | ⟨hsum, -⟩
      · exact absurd hc (hnone k'' hk'')
      · rw [hsum, h0w]; rfl
    · exact path_mono wall nb m0 S h1w

/-- **Path tracing is correct.** If the start `S` is first reached at loop `d`, then after any `T ≥ 2d + 1` loops
a cell is on the path iff it lies on the chain, which goes from `S` to the goal in exactly `d` adjacent steps,
each one step closer to the goal: a shortest path. All other cells have path bit `0`. -/
theorem path_correct (hsym : NbSymm nb) (h0 : Encodes wall nb g 0 m0)
    (hopp : ∀ k v, k < 4 → nb k v ≠ v → nb (3 - k) (nb k v) = v)
    (hinj : ∀ a b v, a < 4 → b < 4 → nb a v = nb b v → nb a v ≠ v → a = b)
    (hS : FirstAt (NbAdj nb) (Open wall) g d S) {T : Nat} (hT : 2 * d + 1 ≤ T) (v : V) :
    (pathSeq wall nb S m0 T v = 1 ↔ ∃ i, Chain wall nb g S i v) ∧
    (pathSeq wall nb S m0 T v = 0 ∨ pathSeq wall nb S m0 T v = 1) := by
  have hsound := path_sound wall nb g m0 S hsym h0 hopp hinj hS T v
  refine ⟨⟨hsound.2, fun ⟨i, hi⟩ => ?_⟩, hsound.1⟩
  have := (chain_first wall nb g S hS hi).1
  exact path_complete wall nb g m0 S hsym h0 hopp hinj hS hi T (by omega)

end Main

end VerifiedLoopedWSP
