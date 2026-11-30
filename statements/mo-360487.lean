import Mathlib

/-!
# Maximal isolation of normalized ternary subset sums

Source: https://mathoverflow.net/questions/360487

For $V = \{-1,0,1\}^d$, take the sum of each subset and normalize every nonzero sum.
The question asks for an upper bound on the maximum distance from one such direction to its
nearest distinct direction, with the aim of improving on the directions of individual
vectors of $V$.

Formalization notes:
* A ternary vector is an integer vector with each coordinate between −1 and 1.
  A finite set represents a subset of the ternary cube, so summands cannot be reused.
* Normalization divides the real coordinates by the square root of their sum of squares.
  Zero sums are excluded and directions that coincide represent a single point.
* The comparison uses the nearest-distinct-point quantity explicitly defined in the question.
  Squared Euclidean distances avoid an extra square root. The bound is $1/2$ for subset-sum
  directions in dimensions at least two. An axis direction in the original set has every
  distinct neighbor farther away.
* The bound is $4$ in dimension one, where the two sets coincide and consist of opposite
  unit directions. The bound is vacuous in dimension zero.
-/

namespace OMA.S_mo_360487

def ternary {d : ℕ} (x : Fin d → ℤ) : Prop :=
  ∀ i, -1 ≤ x i ∧ x i ≤ 1

noncomputable def direction {d : ℕ} (x : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (x i : ℝ) / Real.sqrt (∑ j, (x j : ℝ) ^ 2)

def directions {d : ℕ} : Set (Fin d → ℝ) :=
  {u | ∃ x : Fin d → ℤ, ternary x ∧ x ≠ 0 ∧ direction x = u}

def sumDirections {d : ℕ} : Set (Fin d → ℝ) :=
  {u | ∃ S : Finset (Fin d → ℤ), (∀ x ∈ S, ternary x) ∧
    (∑ x ∈ S, x) ≠ 0 ∧ direction (∑ x ∈ S, x) = u}

noncomputable def sqDist {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i, (u i - v i) ^ 2

theorem main : ∀ d : ℕ,
    (∀ u ∈ (sumDirections : Set (Fin d → ℝ)), ∃ v ∈ sumDirections,
      0 < sqDist u v ∧ sqDist u v ≤ (if 2 ≤ d then (1 : ℝ) / 2 else 4)) ∧
    (2 ≤ d → ∃ u ∈ (directions : Set (Fin d → ℝ)), ∀ v ∈ directions,
      v ≠ u → (1 : ℝ) / 2 < sqDist u v) := by
  sorry

end OMA.S_mo_360487
