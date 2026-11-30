import Mathlib

/-!
# Placing bounds on correlation through correlation with an intermediate variable

Source: https://mathoverflow.net/questions/129650

The question: given samples `X_1, X_2, X_3` (column vectors of length `n`) and the two
Pearson sample correlations `c_12 = cor(X_1, X_2)` and `c_13 = cor(X_1, X_3)`, what can be
said about `c_23 = cor(X_2, X_3)`; one wants bounds `b_1 ≤ c_23 ≤ b_2`. The asker computes
correlations by

  `cor(a, b) = (n Σ a_i b_i - Σ a_i Σ b_i) /
     (√(n Σ a_i^2 - (Σ a_i)^2) √(n Σ b_i^2 - (Σ b_i)^2))`.

`main` states the classical answer: with `c_12, c_13` as above,

  `c_12 c_13 - √((1 - c_12^2)(1 - c_13^2)) ≤ c_23 ≤ c_12 c_13 + √((1 - c_12^2)(1 - c_13^2))`.

(For `c_12 = c_13 = 0.99` this gives `c_23 ≥ 0.9602`.) A disproof would be three samples
of a common length, each with positive sample variance, whose correlation `c_23` lies
outside these bounds.

## Formalization notes

* Samples are vectors `Fin n → ℝ`; `cor` is exactly the formula quoted in the question, with
  `n` cast to `ℝ`.
* The correlation is only defined when the denominators are nonzero, so each sample is
  assumed to have `0 < n Σ x_i^2 - (Σ x_i)^2` (positive sample variance, i.e. the sample is
  not constant). Without this the formula divides by zero, so no hypothesis is dropped.
* `n` is arbitrary; positivity of the variances forces `n ≥ 2`.
* The bound is stated with `Real.sqrt` of the product `(1 - c_12^2)(1 - c_13^2)`; this product
  is a product of two nonnegative reals (correlations lie in `[-1, 1]`), so it agrees with
  `√(1 - c_12^2) √(1 - c_13^2)`.
-/

namespace OMA.S_mo_129650

open Finset

/-- The Pearson sample correlation, by the formula quoted in the question. -/
noncomputable def cor {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  ((n : ℝ) * ∑ i, a i * b i - (∑ i, a i) * (∑ i, b i)) /
    (Real.sqrt ((n : ℝ) * ∑ i, a i ^ 2 - (∑ i, a i) ^ 2) *
      Real.sqrt ((n : ℝ) * ∑ i, b i ^ 2 - (∑ i, b i) ^ 2))

theorem main : ∀ (n : ℕ) (x₁ x₂ x₃ : Fin n → ℝ),
    0 < (n : ℝ) * ∑ i, x₁ i ^ 2 - (∑ i, x₁ i) ^ 2 →
    0 < (n : ℝ) * ∑ i, x₂ i ^ 2 - (∑ i, x₂ i) ^ 2 →
    0 < (n : ℝ) * ∑ i, x₃ i ^ 2 - (∑ i, x₃ i) ^ 2 →
    cor x₁ x₂ * cor x₁ x₃ - Real.sqrt ((1 - cor x₁ x₂ ^ 2) * (1 - cor x₁ x₃ ^ 2)) ≤
        cor x₂ x₃ ∧
      cor x₂ x₃ ≤
        cor x₁ x₂ * cor x₁ x₃ + Real.sqrt ((1 - cor x₁ x₂ ^ 2) * (1 - cor x₁ x₃ ^ 2)) := by
  sorry

end OMA.S_mo_129650
