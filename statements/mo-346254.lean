import Mathlib

/-!
# Extension of universal approximation theorem

Source: https://mathoverflow.net/questions/346254

The question asks whether finite sums of continuous bounded ridge functions
with a common Lipschitz bound can approximate every 1-Lipschitz real function
on the unit cube in dimension at least two.

`main` gives an affirmative answer in the uniform norm. A disproof would
give a dimension in which each positive Lipschitz bound leaves some target
at positive uniform distance from the allowed ridge sums.

Formalization notes:
* The cube inherits the Euclidean metric. A ridge is a profile on the real
  line evaluated at a dot product with a real direction.
* Each profile is continuous and bounded on the whole real line. The number
  of summands is positive, as in the question.
* We answer the existence of a topology by taking the uniform topology.
  Approximation in that topology is expressed by the pointwise error bound
  with one tolerance for every point of the cube.
* The bound is allowed to depend on the dimension and is independent of the
  target function and tolerance.
-/

namespace OMA.S_mo_346254

abbrev Cube (d : ℕ) := {x : EuclideanSpace ℝ (Fin d) // ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

def IsRidgeSum {d : ℕ} (g : Cube d → ℝ) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (v : Fin n → Fin d → ℝ) (f : Fin n → ℝ → ℝ),
    (∀ k, Continuous (f k) ∧ ∃ B : ℝ, ∀ t, |f k t| ≤ B) ∧
    ∀ x, g x = ∑ k, f k (∑ i, v k i * x.val i)

theorem main : ∀ d : ℕ, 2 ≤ d → ∃ L : ℝ, 0 < L ∧
    ∀ f : Cube d → ℝ, (∀ x y, dist (f x) (f y) ≤ dist x y) →
      ∀ ε : ℝ, 0 < ε → ∃ g : Cube d → ℝ, IsRidgeSum g ∧
        (∀ x y, dist (g x) (g y) ≤ L * dist x y) ∧
        ∀ x, dist (g x) (f x) < ε := by
  sorry

end OMA.S_mo_346254
