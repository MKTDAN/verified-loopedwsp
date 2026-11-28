import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Float64, part 1: a rounding model and the absorption lemma

This file starts the float64 proof. It does not model a particular runner yet. It fixes the facts about binary64
round-to-nearest that the proof uses, as hypotheses on a function `rnd : ℝ → ℝ` (`RoundModel`), and proves the
lemma every later step reduces to.

`RoundModel rnd` asks for four standard properties of IEEE 754 binary64 with round-to-nearest:

* `exact_half`: every half-integer `q / 2` with `|q| ≤ 2^42` is a float, so rounding leaves it unchanged;
* `absorb`: a nonzero such half-integer absorbs any addend of size at most `2^-60` (its neighbouring floats are at
  least `2^-54` away);
* `rel`: away from overflow, rounding moves `x` by at most `2^-53 |x| + 2^-1021` (relative error for normal
  results; the absolute term covers gradual underflow and also flush-to-zero, which moves a subnormal by less
  than `2^-1022`);
* `idem`: rounding a float returns it.

These are properties of binary64 itself, not of the network. Deriving them from a concrete definition of binary64
rounding is separate work; here they are explicit hypotheses, visible in every theorem that uses them.

`FSum rnd l s` says that `s` is a value a floating-point summation of the leaves `l` can return, in **any**
order and association: every internal addition is rounded, and the leaves may be permuted. Each leaf is a pair
`(q, x)`: the computed value `x`, and its exact part `q / 2`. A leaf is either exact (`x = q / 2`) or tiny
(`q = 0` and `|x| ≤ c`).

`fsum_exact_or_tiny`: if the exact parts sum to `Q ≠ 0`, the computed sum is exactly `Q / 2`; if they sum to
`0`, it stays tiny (at most `c (2k - 1)` for `k` leaves). This is why the float64 run of the maze network lands
on exact integers after every loop: softmax leakage only ever enters as tiny leaves, and every place it could
accumulate is either absorbed by a nonzero exact part or erased by a clean-up neuron.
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

/-- `FSum rnd l s`: `s` is a possible result of summing the leaves `l` in floating point, in any order. -/
inductive FSum (rnd : ℝ → ℝ) : List (ℤ × ℝ) → ℝ → Prop
  | leaf (p : ℤ × ℝ) : FSum rnd [p] p.2
  | node {l₁ l₂ : List (ℤ × ℝ)} {a b : ℝ} : FSum rnd l₁ a → FSum rnd l₂ b → FSum rnd (l₁ ++ l₂) (rnd (a + b))
  | perm {l₁ l₂ : List (ℤ × ℝ)} {s : ℝ} : l₁.Perm l₂ → FSum rnd l₁ s → FSum rnd l₂ s

/-- Sum of the exact parts. -/
def leafExactSum (l : List (ℤ × ℝ)) : ℤ := (l.map Prod.fst).sum

/-- Sum of the absolute exact parts. -/
def leafAbsSum (l : List (ℤ × ℝ)) : ℤ := (l.map fun p => |p.1|).sum

theorem leafExactSum_append (l₁ l₂ : List (ℤ × ℝ)) : leafExactSum (l₁ ++ l₂) = leafExactSum l₁ + leafExactSum l₂ := by
  simp [leafExactSum]

theorem leafAbsSum_append (l₁ l₂ : List (ℤ × ℝ)) : leafAbsSum (l₁ ++ l₂) = leafAbsSum l₁ + leafAbsSum l₂ := by
  simp [leafAbsSum]

theorem leafAbsSum_nonneg (l : List (ℤ × ℝ)) : 0 ≤ leafAbsSum l := by
  unfold leafAbsSum
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (abs_nonneg _) ih

theorem abs_exactSum_le (l : List (ℤ × ℝ)) : |leafExactSum l| ≤ leafAbsSum l := by
  unfold leafExactSum leafAbsSum
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

theorem leafExactSum_perm {l₁ l₂ : List (ℤ × ℝ)} (h : l₁.Perm l₂) : leafExactSum l₁ = leafExactSum l₂ :=
  (h.map _).sum_eq

theorem leafAbsSum_perm {l₁ l₂ : List (ℤ × ℝ)} (h : l₁.Perm l₂) : leafAbsSum l₁ = leafAbsSum l₂ :=
  (h.map _).sum_eq

/-- A leaf is exact (`x = q / 2`) or tiny (`q = 0`, `|x| ≤ c`). -/
def LeafOK (c : ℝ) (p : ℤ × ℝ) : Prop := p.2 = (p.1 : ℝ) / 2 ∨ (p.1 = 0 ∧ |p.2| ≤ c)

theorem FSum.length_pos {rnd : ℝ → ℝ} {l : List (ℤ × ℝ)} {s : ℝ} (h : FSum rnd l s) : 0 < l.length := by
  induction h with
  | leaf p => simp
  | node _ _ ih₁ _ => rw [List.length_append]; omega
  | perm hp _ ih => rw [← hp.length_eq]; exact ih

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
total whenever that total is nonzero, and stays tiny when it is zero. Requirements: at most `2^50` leaves, exact
parts of total size at most `2^42` (as numerators of halves), and a tiny bound `c` with
`etaRound ≤ c / 2` and `2^51 c ≤ 2^-60`. -/
theorem fsum_exact_or_tiny {rnd : ℝ → ℝ} (hR : RoundModel rnd) {c : ℝ} (hc0 : 0 ≤ c)
    (hcη : etaRound ≤ c / 2) (hc60 : c * 2 ^ 51 ≤ ((2 : ℝ) ^ 60)⁻¹)
    {l : List (ℤ × ℝ)} {s : ℝ} (h : FSum rnd l s) :
    (∀ p ∈ l, LeafOK c p) → leafAbsSum l ≤ 2 ^ 42 → l.length ≤ 2 ^ 50 →
      (leafExactSum l ≠ 0 → s = (leafExactSum l : ℝ) / 2) ∧
      (leafExactSum l = 0 → |s| ≤ c * (2 * l.length - 1)) := by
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
    have hl₁ : ∀ p ∈ l₁, LeafOK c p := fun p hp => hl p (List.mem_append_left _ hp)
    have hl₂ : ∀ p ∈ l₂, LeafOK c p := fun p hp => hl p (List.mem_append_right _ hp)
    rw [leafAbsSum_append] at habs
    have hA₁ := leafAbsSum_nonneg l₁
    have hA₂ := leafAbsSum_nonneg l₂
    rw [List.length_append] at hlen ⊢
    obtain ⟨e₁, t₁⟩ := ih₁ hl₁ (by omega) (by omega)
    obtain ⟨e₂, t₂⟩ := ih₂ hl₂ (by omega) (by omega)
    rw [leafExactSum_append]
    have hQ₁ := abs_exactSum_le l₁
    have hQ₂ := abs_exactSum_le l₂
    have hQ₁' : |leafExactSum l₁| ≤ 2 ^ 42 := hQ₁.trans (by omega)
    have hQ₂' : |leafExactSum l₂| ≤ 2 ^ 42 := hQ₂.trans (by omega)
    have hQ : |leafExactSum l₁ + leafExactSum l₂| ≤ 2 ^ 42 := (abs_add_le _ _).trans (by omega)
    have hp₁ := h₁.length_pos
    have hp₂ := h₂.length_pos
    have hk₁ : (1 : ℝ) ≤ l₁.length := by exact_mod_cast hp₁
    have hk₂ : (1 : ℝ) ≤ l₂.length := by exact_mod_cast hp₂
    have hk : ((l₁.length : ℝ) + l₂.length) ≤ 2 ^ 50 := by exact_mod_cast hlen
    -- a tiny subtree is below the absorption threshold
    have small : ∀ (x : ℝ) (k : ℝ), k ≤ 2 ^ 50 → |x| ≤ c * (2 * k - 1) → |x| ≤ ((2 : ℝ) ^ 60)⁻¹ := by
      intro x k hk' hx
      have : c * (2 * k - 1) ≤ c * 2 ^ 51 := mul_le_mul_of_nonneg_left (by linarith) hc0
      linarith
    by_cases q₁ : leafExactSum l₁ = 0 <;> by_cases q₂ : leafExactSum l₂ = 0
    · -- both tiny
      have hz : leafExactSum l₁ + leafExactSum l₂ = 0 := by rw [q₁, q₂]; rfl
      refine ⟨fun h => absurd hz h, fun _ => ?_⟩
      have hab : |a + b| ≤ c * (2 * ((l₁.length : ℝ) + l₂.length) - 2) := by
        have h1 := abs_add_le a b
        have h2 := t₁ q₁
        have h3 := t₂ q₂
        linarith
      have := rnd_tiny hR hc0 hcη hc60 (k := 2 * ((l₁.length : ℝ) + l₂.length)) (by linarith) hab
      push_cast
      linarith
    · -- left tiny, right exact
      have hz : leafExactSum l₁ + leafExactSum l₂ = leafExactSum l₂ := by rw [q₁, zero_add]
      rw [hz]
      refine ⟨fun _ => ?_, fun h => absurd h q₂⟩
      rw [e₂ q₂, add_comm a]
      exact hR.absorb _ q₂ hQ₂' a (small a l₁.length (by linarith) (t₁ q₁))
    · -- left exact, right tiny
      have hz : leafExactSum l₁ + leafExactSum l₂ = leafExactSum l₁ := by rw [q₂, add_zero]
      rw [hz]
      refine ⟨fun _ => ?_, fun h => absurd h q₁⟩
      rw [e₁ q₁]
      exact hR.absorb _ q₁ hQ₁' b (small b l₂.length (by linarith) (t₂ q₂))
    · -- both exact
      have hsum : a + b = ((leafExactSum l₁ + leafExactSum l₂ : ℤ) : ℝ) / 2 := by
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
    rw [← leafAbsSum_perm hp] at habs
    rw [← hp.length_eq] at hlen ⊢
    rw [← leafExactSum_perm hp]
    exact ih hl' habs hlen

/-- **Softmax denominator.** Summing, in any order, one exact `1` (the winning key's `exp 0`) and tiny values
(the leaked `exp` of every other key) gives exactly `1` in floating point. -/
theorem fsum_eq_one {rnd : ℝ → ℝ} (hR : RoundModel rnd) {c : ℝ} (hc0 : 0 ≤ c)
    (hcη : etaRound ≤ c / 2) (hc60 : c * 2 ^ 51 ≤ ((2 : ℝ) ^ 60)⁻¹)
    {l : List (ℤ × ℝ)} {s : ℝ} (h : FSum rnd l s) (hl : ∀ p ∈ l, LeafOK c p)
    (habs : leafAbsSum l ≤ 2 ^ 42) (hlen : l.length ≤ 2 ^ 50) (hsum : leafExactSum l = 2) : s = 1 := by
  have := (fsum_exact_or_tiny hR hc0 hcη hc60 h hl habs hlen).1 (by rw [hsum]; decide)
  rw [this, hsum]
  norm_num

end VerifiedLoopedWSP
