import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Float64, part 1: a rounding model and the absorption lemma

This file fixes the facts about binary64 round-to-nearest that the float64 proof uses, as hypotheses on a function
`rnd : ℝ → ℝ` (`RoundModel`), and proves the lemma every later step reduces to.

`RoundModel rnd` asks for five standard properties of IEEE 754 binary64 with round-to-nearest:

* `exact_half`: every half-integer `q / 2` with `|q| ≤ 2^42` is a float, so rounding leaves it unchanged;
* `absorb`: a nonzero such half-integer absorbs any addend of size at most `2^-60` (its neighbouring floats are at
  least `2^-54` away);
* `rel`: away from overflow, rounding moves `x` by at most `2^-53 |x| + 2^-1021` (relative error for normal
  results; the absolute term covers gradual underflow and also flush-to-zero, which moves a subnormal by less
  than `2^-1022`);
* `idem`: rounding a float returns it;
* `neg`: rounding is symmetric, `rnd (-x) = -rnd x`.

These are properties of binary64 itself, not of the network. Deriving them from a concrete definition of binary64
rounding is separate work; here they are explicit hypotheses, visible in every theorem that uses them.

`FSum rnd l s` says that `s` is a value a floating-point summation of the list `l` can return, in **any** order
and association: every internal addition is rounded, and the summands may be permuted.

* `fsum_exact_or_tiny`: give every summand an exact part `ex x / 2`; each summand is either exactly its exact part
  or tiny (`ex x = 0` and `|x| ≤ c`). If the exact parts sum to `Q ≠ 0`, the computed sum is exactly `Q / 2`; if
  they sum to `0`, it stays tiny (at most `c (2k - 1)` for `k` summands).
* `fsum_exact`: if every summand is an exact half-integer, the computed sum is the exact sum.
* `fsum_single`: if every summand is a float and at most one is nonzero, the computed sum is that summand.

This is why the float64 run of the maze network lands on exact integers after every loop: softmax leakage only
ever enters as tiny summands, and every place it could accumulate is either absorbed by a nonzero exact part or
erased by a clean-up neuron.
-/

namespace VerifiedLoopedWSP

open Real

/-- The absolute rounding error allowed near zero, `2^-1021`. It covers gradual underflow (at most `2^-1075`)
and flush-to-zero of subnormal results (less than `2^-1022`). -/
@[irreducible] noncomputable def etaRound : ℝ := ((2 : ℝ) ^ 1021)⁻¹

/-- Facts about binary64 round-to-nearest used by the float64 proof. -/
structure RoundModel (rnd : ℝ → ℝ) : Prop where
  exact_half : ∀ q : ℤ, |q| ≤ 2 ^ 42 → rnd ((q : ℝ) / 2) = (q : ℝ) / 2
  absorb : ∀ q : ℤ, q ≠ 0 → |q| ≤ 2 ^ 42 → ∀ t : ℝ, |t| ≤ ((2 : ℝ) ^ 60)⁻¹ →
    rnd ((q : ℝ) / 2 + t) = (q : ℝ) / 2
  rel : ∀ x : ℝ, |x| ≤ 2 ^ 100 → |rnd x - x| ≤ ((2 : ℝ) ^ 53)⁻¹ * |x| + etaRound
  idem : ∀ x : ℝ, rnd (rnd x) = rnd x
  neg : ∀ x : ℝ, rnd (-x) = -rnd x

theorem RoundModel.zero {rnd : ℝ → ℝ} (hR : RoundModel rnd) : rnd 0 = 0 := by
  have := hR.exact_half 0 (by norm_num)
  simpa using this

/-- `FSum rnd l s`: `s` is a possible result of summing `l` in floating point, in any order. -/
inductive FSum (rnd : ℝ → ℝ) : List ℝ → ℝ → Prop
  | leaf (x : ℝ) : FSum rnd [x] x
  | node {l₁ l₂ : List ℝ} {a b : ℝ} : FSum rnd l₁ a → FSum rnd l₂ b → FSum rnd (l₁ ++ l₂) (rnd (a + b))
  | perm {l₁ l₂ : List ℝ} {s : ℝ} : l₁.Perm l₂ → FSum rnd l₁ s → FSum rnd l₂ s

theorem FSum.length_pos {rnd : ℝ → ℝ} {l : List ℝ} {s : ℝ} (h : FSum rnd l s) : 0 < l.length := by
  induction h with
  | leaf p => simp
  | node _ _ ih₁ _ => rw [List.length_append]; omega
  | perm hp _ ih => rw [← hp.length_eq]; exact ih

section Annotated

variable (ex : ℝ → ℤ)

/-- Sum of the exact parts (as numerators of halves). -/
def leafExactSum (l : List ℝ) : ℤ := (l.map ex).sum

/-- Sum of the absolute exact parts. -/
def leafAbsSum (l : List ℝ) : ℤ := (l.map fun x => |ex x|).sum

theorem leafExactSum_append (l₁ l₂ : List ℝ) :
    leafExactSum ex (l₁ ++ l₂) = leafExactSum ex l₁ + leafExactSum ex l₂ := by
  simp [leafExactSum]

theorem leafAbsSum_append (l₁ l₂ : List ℝ) :
    leafAbsSum ex (l₁ ++ l₂) = leafAbsSum ex l₁ + leafAbsSum ex l₂ := by
  simp [leafAbsSum]

theorem leafAbsSum_nonneg (l : List ℝ) : 0 ≤ leafAbsSum ex l := by
  unfold leafAbsSum
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (abs_nonneg _) ih

theorem abs_leafExactSum_le (l : List ℝ) : |leafExactSum ex l| ≤ leafAbsSum ex l := by
  unfold leafExactSum leafAbsSum
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

theorem leafExactSum_perm {l₁ l₂ : List ℝ} (h : l₁.Perm l₂) : leafExactSum ex l₁ = leafExactSum ex l₂ :=
  (h.map _).sum_eq

theorem leafAbsSum_perm {l₁ l₂ : List ℝ} (h : l₁.Perm l₂) : leafAbsSum ex l₁ = leafAbsSum ex l₂ :=
  (h.map _).sum_eq

/-- A summand is exact (`x = ex x / 2`) or tiny (`ex x = 0`, `|x| ≤ c`). -/
def LeafOK (c : ℝ) (x : ℝ) : Prop := x = (ex x : ℝ) / 2 ∨ (ex x = 0 ∧ |x| ≤ c)

end Annotated

/-- Rounding a tiny sum keeps it within the next tiny bound. -/
theorem rnd_tiny {rnd : ℝ → ℝ} (hR : RoundModel rnd) {c : ℝ} (hc0 : 0 ≤ c)
    (hcη : etaRound ≤ c / 2) (hc60 : c * 2 ^ 51 ≤ ((2 : ℝ) ^ 60)⁻¹)
    {x : ℝ} {k : ℝ} (hk : k ≤ 2 ^ 51) (hx : |x| ≤ c * (k - 2)) :
    |rnd x| ≤ c * (k - 1) := by
  have hck : c * (k - 2) ≤ c * 2 ^ 51 := mul_le_mul_of_nonneg_left (by linarith) hc0
  have hx100 : |x| ≤ 2 ^ 100 := by
    have : ((2 : ℝ) ^ 60)⁻¹ ≤ 2 ^ 100 := by norm_num
    linarith
  have hr := hR.rel x hx100
  have hu : ((2 : ℝ) ^ 53)⁻¹ * |x| ≤ c / 2 := by
    have h1 : ((2 : ℝ) ^ 53)⁻¹ * |x| ≤ ((2 : ℝ) ^ 53)⁻¹ * (c * 2 ^ 51) :=
      mul_le_mul_of_nonneg_left (hx.trans hck) (by positivity)
    have h2 : ((2 : ℝ) ^ 53)⁻¹ * (c * 2 ^ 51) = c / 4 := by ring
    linarith
  have hdiff : |rnd x| ≤ |x| + |rnd x - x| := by
    have := abs_add_le (rnd x - x) x
    simp only [sub_add_cancel] at this
    linarith
  linarith

/-- **Absorption.** A floating-point sum, in any order, of exact half-integers and tiny values equals the exact
total whenever that total is nonzero, and stays tiny when it is zero. Requirements: at most `2^50` summands, exact
parts of total size at most `2^42` (as numerators of halves), and a tiny bound `c` with
`etaRound ≤ c / 2` and `2^51 c ≤ 2^-60`. -/
theorem fsum_exact_or_tiny {rnd : ℝ → ℝ} (hR : RoundModel rnd) (ex : ℝ → ℤ) {c : ℝ} (hc0 : 0 ≤ c)
    (hcη : etaRound ≤ c / 2) (hc60 : c * 2 ^ 51 ≤ ((2 : ℝ) ^ 60)⁻¹)
    {l : List ℝ} {s : ℝ} (h : FSum rnd l s) :
    (∀ x ∈ l, LeafOK ex c x) → leafAbsSum ex l ≤ 2 ^ 42 → l.length ≤ 2 ^ 50 →
      (leafExactSum ex l ≠ 0 → s = (leafExactSum ex l : ℝ) / 2) ∧
      (leafExactSum ex l = 0 → |s| ≤ c * (2 * l.length - 1)) := by
  induction h with
  | leaf p =>
    intro hl _ _
    have hp := hl p List.mem_cons_self
    simp only [leafExactSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil]
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · rcases hp with hp | hp
      · exact hp
      · exact absurd hp.1 hq
    · rcases hp with hp | hp
      · rw [hp, hq]; norm_num; exact hc0
      · norm_num; exact hp.2
  | @node l₁ l₂ a b h₁ h₂ ih₁ ih₂ =>
    intro hl habs hlen
    have hl₁ : ∀ x ∈ l₁, LeafOK ex c x := fun p hp => hl p (List.mem_append_left _ hp)
    have hl₂ : ∀ x ∈ l₂, LeafOK ex c x := fun p hp => hl p (List.mem_append_right _ hp)
    rw [leafAbsSum_append] at habs
    have hA₁ := leafAbsSum_nonneg ex l₁
    have hA₂ := leafAbsSum_nonneg ex l₂
    rw [List.length_append] at hlen ⊢
    obtain ⟨e₁, t₁⟩ := ih₁ hl₁ (by omega) (by omega)
    obtain ⟨e₂, t₂⟩ := ih₂ hl₂ (by omega) (by omega)
    rw [leafExactSum_append]
    have hQ₁ := abs_leafExactSum_le ex l₁
    have hQ₂ := abs_leafExactSum_le ex l₂
    have hQ₁' : |leafExactSum ex l₁| ≤ 2 ^ 42 := hQ₁.trans (by omega)
    have hQ₂' : |leafExactSum ex l₂| ≤ 2 ^ 42 := hQ₂.trans (by omega)
    have hQ : |leafExactSum ex l₁ + leafExactSum ex l₂| ≤ 2 ^ 42 := (abs_add_le _ _).trans (by omega)
    have hp₁ := h₁.length_pos
    have hp₂ := h₂.length_pos
    have hk₁ : (1 : ℝ) ≤ l₁.length := by exact_mod_cast hp₁
    have hk₂ : (1 : ℝ) ≤ l₂.length := by exact_mod_cast hp₂
    have hk : ((l₁.length : ℝ) + l₂.length) ≤ 2 ^ 50 := by exact_mod_cast hlen
    have small : ∀ (x : ℝ) (k : ℝ), k ≤ 2 ^ 50 → |x| ≤ c * (2 * k - 1) → |x| ≤ ((2 : ℝ) ^ 60)⁻¹ := by
      intro x k hk' hx
      have : c * (2 * k - 1) ≤ c * 2 ^ 51 := mul_le_mul_of_nonneg_left (by linarith) hc0
      linarith
    by_cases q₁ : leafExactSum ex l₁ = 0 <;> by_cases q₂ : leafExactSum ex l₂ = 0
    · have hz : leafExactSum ex l₁ + leafExactSum ex l₂ = 0 := by rw [q₁, q₂]; rfl
      refine ⟨fun h => absurd hz h, fun _ => ?_⟩
      have hab : |a + b| ≤ c * (2 * ((l₁.length : ℝ) + l₂.length) - 2) := by
        have h1 := abs_add_le a b
        have h2 := t₁ q₁
        have h3 := t₂ q₂
        linarith
      have := rnd_tiny hR hc0 hcη hc60 (k := 2 * ((l₁.length : ℝ) + l₂.length)) (by linarith) hab
      push_cast
      linarith
    · have hz : leafExactSum ex l₁ + leafExactSum ex l₂ = leafExactSum ex l₂ := by rw [q₁, zero_add]
      rw [hz]
      refine ⟨fun _ => ?_, fun h => absurd h q₂⟩
      rw [e₂ q₂, add_comm a]
      exact hR.absorb _ q₂ hQ₂' a (small a l₁.length (by linarith) (t₁ q₁))
    · have hz : leafExactSum ex l₁ + leafExactSum ex l₂ = leafExactSum ex l₁ := by rw [q₂, add_zero]
      rw [hz]
      refine ⟨fun _ => ?_, fun h => absurd h q₁⟩
      rw [e₁ q₁]
      exact hR.absorb _ q₁ hQ₁' b (small b l₂.length (by linarith) (t₂ q₂))
    · have hsum : a + b = ((leafExactSum ex l₁ + leafExactSum ex l₂ : ℤ) : ℝ) / 2 := by
        rw [e₁ q₁, e₂ q₂]; push_cast; ring
      rw [hsum, hR.exact_half _ hQ]
      refine ⟨fun _ => rfl, fun h0 => ?_⟩
      rw [h0]
      have : (0 : ℝ) ≤ c * (2 * ((l₁.length : ℝ) + l₂.length) - 1) :=
        mul_nonneg hc0 (by linarith)
      push_cast
      simpa using this
  | perm hp _ ih =>
    intro hl habs hlen
    have hl' := fun p hm => hl p (hp.mem_iff.mp hm)
    rw [← leafAbsSum_perm ex hp] at habs
    rw [← hp.length_eq] at hlen ⊢
    rw [← leafExactSum_perm ex hp]
    exact ih hl' habs hlen

/-- **Softmax denominator.** Summing, in any order, one exact `1` (the winning key's `exp 0`) and tiny values
(the leaked `exp` of every other key) gives exactly `1` in floating point. -/
theorem fsum_eq_one {rnd : ℝ → ℝ} (hR : RoundModel rnd) (ex : ℝ → ℤ) {c : ℝ} (hc0 : 0 ≤ c)
    (hcη : etaRound ≤ c / 2) (hc60 : c * 2 ^ 51 ≤ ((2 : ℝ) ^ 60)⁻¹)
    {l : List ℝ} {s : ℝ} (h : FSum rnd l s) (hl : ∀ x ∈ l, LeafOK ex c x)
    (habs : leafAbsSum ex l ≤ 2 ^ 42) (hlen : l.length ≤ 2 ^ 50) (hsum : leafExactSum ex l = 2) : s = 1 := by
  have := (fsum_exact_or_tiny hR ex hc0 hcη hc60 h hl habs hlen).1 (by rw [hsum]; decide)
  rw [this, hsum]
  norm_num

/-- **Exact summands.** If every summand is an exact half-integer, the floating-point sum, in any order, is the
exact sum (zero included). -/
theorem fsum_exact {rnd : ℝ → ℝ} (hR : RoundModel rnd) (ex : ℝ → ℤ) {l : List ℝ} {s : ℝ}
    (h : FSum rnd l s) : (∀ x ∈ l, x = (ex x : ℝ) / 2) → leafAbsSum ex l ≤ 2 ^ 42 →
      s = (leafExactSum ex l : ℝ) / 2 := by
  induction h with
  | leaf p =>
    intro hl _
    simpa [leafExactSum] using hl p List.mem_cons_self
  | @node l₁ l₂ a b _ _ ih₁ ih₂ =>
    intro hl habs
    rw [leafAbsSum_append] at habs
    have hA₁ := leafAbsSum_nonneg ex l₁
    have hA₂ := leafAbsSum_nonneg ex l₂
    have e₁ := ih₁ (fun x hx => hl x (List.mem_append_left _ hx)) (by omega)
    have e₂ := ih₂ (fun x hx => hl x (List.mem_append_right _ hx)) (by omega)
    have hQ : |leafExactSum ex l₁ + leafExactSum ex l₂| ≤ 2 ^ 42 :=
      (abs_add_le _ _).trans ((add_le_add (abs_leafExactSum_le ex l₁) (abs_leafExactSum_le ex l₂)).trans habs)
    rw [leafExactSum_append, e₁, e₂]
    have hsum : (leafExactSum ex l₁ : ℝ) / 2 + (leafExactSum ex l₂ : ℝ) / 2 =
        ((leafExactSum ex l₁ + leafExactSum ex l₂ : ℤ) : ℝ) / 2 := by push_cast; ring
    rw [hsum, hR.exact_half _ hQ]
  | perm hp _ ih =>
    intro hl habs
    rw [← leafAbsSum_perm ex hp] at habs
    rw [← leafExactSum_perm ex hp]
    exact ih (fun x hx => hl x (hp.mem_iff.mp hx)) habs

theorem sum_filter_ne_zero (l : List ℝ) : (l.filter (· ≠ 0)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.filter_cons]
    split <;> simp_all

theorem sum_of_filter_empty (l : List ℝ) (h : (l.filter (· ≠ 0)).length = 0) : l.sum = 0 := by
  rw [← sum_filter_ne_zero, List.length_eq_zero_iff.mp h, List.sum_nil]

/-- The plain sum of floats with at most one nonzero is a float. -/
theorem rnd_sum_single {rnd : ℝ → ℝ} (hR : RoundModel rnd) (l : List ℝ) (hf : ∀ x ∈ l, rnd x = x)
    (hn : (l.filter (· ≠ 0)).length ≤ 1) : rnd l.sum = l.sum := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with h0 | h1
  · rw [sum_of_filter_empty l h0, hR.zero]
  · obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp h1
    have hmem : y ∈ l := by
      have : y ∈ l.filter (· ≠ 0) := by rw [hy]; exact List.mem_singleton_self y
      exact (List.mem_filter.mp this).1
    rw [← sum_filter_ne_zero, hy, List.sum_singleton]
    exact hf y hmem

/-- **One nonzero summand.** If every summand is a float and at most one is nonzero, the floating-point sum, in
any order, is the plain sum. -/
theorem fsum_single {rnd : ℝ → ℝ} (hR : RoundModel rnd) {l : List ℝ} {s : ℝ} (h : FSum rnd l s) :
    (∀ x ∈ l, rnd x = x) → (l.filter (· ≠ 0)).length ≤ 1 → s = l.sum := by
  induction h with
  | leaf p => intro _ _; simp
  | @node l₁ l₂ a b _ _ ih₁ ih₂ =>
    intro hf hn
    rw [List.filter_append, List.length_append] at hn
    have hf₁ : ∀ x ∈ l₁, rnd x = x := fun x hx => hf x (List.mem_append_left _ hx)
    have hf₂ : ∀ x ∈ l₂, rnd x = x := fun x hx => hf x (List.mem_append_right _ hx)
    rw [List.sum_append, ih₁ hf₁ (by omega), ih₂ hf₂ (by omega)]
    rcases (by omega : (l₁.filter (· ≠ 0)).length = 0 ∨ (l₂.filter (· ≠ 0)).length = 0) with h0 | h0
    · rw [sum_of_filter_empty l₁ h0, zero_add, rnd_sum_single hR l₂ hf₂ (by omega)]
    · rw [sum_of_filter_empty l₂ h0, add_zero, rnd_sum_single hR l₁ hf₁ (by omega)]
  | perm hp _ ih =>
    intro hf hn
    rw [← hp.sum_eq]
    exact ih (fun x hx => hf x (hp.mem_iff.mp hx)) (by rw [(hp.filter _).length_eq]; exact hn)

end VerifiedLoopedWSP
