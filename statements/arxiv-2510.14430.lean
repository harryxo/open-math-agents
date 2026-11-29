import Mathlib

/-!
# Partial least squares can use fewer degrees of freedom than directions

Source: https://arxiv.org/abs/2510.14430
Credit: @harryxo

Section 4.2 of Paolo Foschi's paper refutes the claim that the generalized degrees of freedom
of partial least squares always exceeds the number of directions. Here the counterexample
has two directions and independent Gaussian noise of positive variance.

Formalization notes:
* Work in the principal axes of the normal equations, with positive distinct eigenvalues
  `eigenvalues i = (scale i)^2`. The response is `mean i + σ * scale i * z i`, where the `z i` are
  independent standard normals. This is the response covariance `σ² Λ` of Section 2.
* For two directions, the Cauchy–Binet weights of equation (6) are indexed by pairs.
  Both orders of each pair occur, which doubles numerator and denominator. Diagonal pairs
  contribute zero. The trace uses equation (19), with shrinkages given by equation (5)
  averaged by these weights. The diagonal of the projection is the normalized sum of the
  weights of pairs containing the given coordinate. This follows by expanding the two-by-two
  normal determinant in the squared responses and taking its logarithmic derivative with respect to
  the logarithm of the squared response of that coordinate.
* Positivity of the sum of weights is the nonsingularity condition for the PLS fit.
  The integral is the expected Jacobian trace. The conclusion is strictly below two.
-/

namespace OMA.S_arxiv_2510_14430

open MeasureTheory ProbabilityTheory

noncomputable def pairWeight {m : ℕ} (eigenvalues y : Fin m → ℝ) (a b : Fin m) : ℝ :=
  eigenvalues a * eigenvalues b * (y a)^2 * (y b)^2 * (eigenvalues a - eigenvalues b)^2

noncomputable def weightTotal {m : ℕ} (eigenvalues y : Fin m → ℝ) : ℝ :=
  ∑ p : Fin m × Fin m, pairWeight eigenvalues y p.1 p.2

noncomputable def pairAverage {m : ℕ} (eigenvalues y : Fin m → ℝ)
    (f : Fin m × Fin m → ℝ) : ℝ :=
  (∑ p, pairWeight eigenvalues y p.1 p.2 * f p) / weightTotal eigenvalues y

noncomputable def cornerShrinkage {m : ℕ} (eigenvalues : Fin m → ℝ)
    (i : Fin m) (p : Fin m × Fin m) : ℝ :=
  1 - (1 - eigenvalues i / eigenvalues p.1) * (1 - eigenvalues i / eigenvalues p.2)

noncomputable def plsTrace {m : ℕ} (eigenvalues y : Fin m → ℝ) : ℝ :=
  ∑ i, let leverage := pairAverage eigenvalues y (fun p => if i = p.1 ∨ i = p.2 then 1 else 0)
       let shrinkage := pairAverage eigenvalues y (cornerShrinkage eigenvalues i)
       (1 - 2 * leverage) * shrinkage + 2 * leverage

noncomputable def standardNormalProduct (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m => gaussianReal 0 1)

noncomputable def response {m : ℕ} (scale mean : Fin m → ℝ) (σ : ℝ)
    (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  mean i + σ * scale i * z i

theorem main : ∃ (m : ℕ) (scale mean : Fin m → ℝ) (σ : ℝ),
    2 < m ∧ (∀ i, 0 < scale i) ∧ StrictAnti scale ∧ 0 < σ ∧
    (∀ᵐ z ∂standardNormalProduct m,
      0 < weightTotal (fun i => (scale i)^2) (response scale mean σ z)) ∧
    Integrable (fun z => plsTrace (fun i => (scale i)^2) (response scale mean σ z))
      (standardNormalProduct m) ∧
    (∫ z, plsTrace (fun i => (scale i)^2) (response scale mean σ z)
      ∂standardNormalProduct m) < 2 := by
  sorry

end OMA.S_arxiv_2510_14430
