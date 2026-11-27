import VerifiedLoopedWSP.Weights

/-!
# Layer B, part 3: the attention heads select the intended neighbour with a score gap of 100

Every published query weight is `100 * sqrt 8` times a small integer and every key weight is an integer
(`python/export_lean.py` checks this and writes the integers to `Weights.lean`). With `d_k = 8`, the score
`q · k / sqrt d_k` is therefore exactly `100 * headScore`, where `headScore` is an integer bilinear form.

* `headScore_eq`: for a query cell at `(r, c)` and a key cell at `(x, y)`, head `k` computes
  `score (r + dr k) (c + dc k) x y = 2ax + 2by - x² - y²`, that is, minus the squared distance from the key to
  the head's target cell, plus a constant. The targets are below, left, right and above (`D L R U`).
* `attention_gap`: on an `n × n` grid the best key is the target clamped to the grid (the neighbour, or the
  cell itself on the border), and every other key scores at least `1` lower, so at least `100` lower in the
  published units.

Turning the gap into "softmax puts mass `≥ 1 - (n² - 1) e^{-100}` on the winner" needs `Real.exp` and is stated
with Mathlib separately. The position coordinates `0 .. 3` read here are never written by the block (attention
writes `15 .. 34`, the MLP writes `7 .. 34`), so they keep their embedding values on every loop.
-/

namespace VerifiedLoopedWSP

/-- Coordinate `o` of `h W` for a sparse matrix given as `(input, output, value)` triples. -/
def matCol : List (Nat × Nat × Int) → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | (i, o', w) :: l, h, o => (if o' = o then w * h i else 0) + matCol l h o

/-- Head `k`'s score of query state `hq` against key state `hk`, divided by `100`. -/
def headScore (k : Nat) (hq hk : Nat → Int) : Int :=
  [0, 1, 2, 3, 4, 5, 6, 7].foldr
    (fun d acc => matCol mazeWq hq (8 * k + d) * matCol mazeWk hk (8 * k + d) + acc) 0

/-- Row and column offsets of the four heads' targets: below, left, right, above. -/
def dr : Nat → Int
  | 0 => 1 | 3 => -1 | _ => 0
def dc : Nat → Int
  | 1 => -1 | 2 => 1 | _ => 0

/-- Score against a key at `(x, y)` for target `(a, b)`: `-(x - a)² - (y - b)²` up to a constant. -/
def score (a b x y : Int) : Int := 2 * a * x + 2 * b * y - x * x - y * y

/-- The published query and key weights compute `score` towards the head's neighbour. Only the position
coordinates are read: `0` (constant 1), `1` row, `2` column, `3` row² + column². -/
theorem headScore_eq (k : Nat) (hk4 : k < 4) (hq hk : Nat → Int) (r c x y : Int)
    (q0 : hq 0 = 1) (q1 : hq 1 = r) (q2 : hq 2 = c)
    (k1 : hk 1 = x) (k2 : hk 2 = y) (k3 : hk 3 = x * x + y * y) :
    headScore k hq hk = score (r + dr k) (c + dc k) x y := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [headScore, matCol, mazeWq, mazeWk, score, dr, dc, q0, q1, q2, k1, k2, k3] <;> grind

/-- Clamp `a` into `0 .. n - 1`. -/
def clampI (n a : Int) : Int := max 0 (min (n - 1) a)

theorem one_le_mul_self (d : Int) (h : d ≠ 0) : 1 ≤ d * d := by
  rcases Int.lt_or_gt_of_ne h with h | h
  · have : 1 ≤ (-d) * (-d) :=
      Int.mul_le_mul (a := 1) (b := 1) (by omega) (by omega) (by omega) (by omega)
    rw [Int.neg_mul_neg] at this
    exact this
  · exact Int.mul_le_mul (a := 1) (b := 1) (by omega) (by omega) (by omega) (by omega)

/-- One coordinate of the gap: for a target at most one step outside `0 .. n - 1`, the clamped target is the
unique best grid point, and every other grid point is at least `1` worse. -/
theorem gap1 (n a x : Int) (ha : -1 ≤ a ∧ a ≤ n) (hx : 0 ≤ x ∧ x < n) :
    2 * a * x - x * x + (if x = clampI n a then 0 else 1) ≤
      2 * a * clampI n a - clampI n a * clampI n a := by
  unfold clampI
  split
  · next h => rw [h]; omega
  · next h =>
    have hd := one_le_mul_self (x - max 0 (min (n - 1) a)) (by omega)
    by_cases h0 : a < 0
    · have : max 0 (min (n - 1) a) = 0 := by omega
      rw [this] at hd ⊢
      have ha' : a = -1 := by omega
      subst ha'; grind
    · by_cases h1 : a < n
      · have : max 0 (min (n - 1) a) = a := by omega
        rw [this] at hd ⊢; grind
      · have : max 0 (min (n - 1) a) = n - 1 := by omega
        rw [this] at hd ⊢
        have ha' : a = n := by omega
        subst ha'; grind

/-- **Hard attention, exact part.** On an `n × n` grid, head `k` of a query cell `(r, c)` scores the clamped
target `(clampI n (r + dr k), clampI n (c + dc k))` strictly highest, and every other cell at least `1` lower
(`100` in the published units). -/
theorem attention_gap (n r c x y : Int) (k : Nat) (hk4 : k < 4)
    (hr : 0 ≤ r ∧ r < n) (hc : 0 ≤ c ∧ c < n) (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < n)
    (hne : ¬ (x = clampI n (r + dr k) ∧ y = clampI n (c + dc k))) :
    score (r + dr k) (c + dc k) x y + 1 ≤
      score (r + dr k) (c + dc k) (clampI n (r + dr k)) (clampI n (c + dc k)) := by
  have hdr : -1 ≤ dr k ∧ dr k ≤ 1 := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [dr]
  have hdc : -1 ≤ dc k ∧ dc k ≤ 1 := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [dc]
  have g1 := gap1 n (r + dr k) x (by omega) hx
  have g2 := gap1 n (c + dc k) y (by omega) hy
  unfold score
  split at g1 <;> split at g2 <;> grind

/-- The winning key is the intended neighbour when it lies inside the grid, and the query cell itself
otherwise. -/
theorem winner_is_neighbour_or_self (n r : Int) (d : Int) (hr : 0 ≤ r ∧ r < n) (hd : -1 ≤ d ∧ d ≤ 1) :
    clampI n (r + d) = if 0 ≤ r + d ∧ r + d < n then r + d else r := by
  unfold clampI
  split <;> omega

end VerifiedLoopedWSP
