import Mathlib

/-!
# The Gaussian convolution of a nonzero Lᵖ function is nowhere locally constant

Source: https://mathoverflow.net/questions/437639

The question asks whether the convolution of the modulus of a nonzero
Lᵖ function with the normalized Gaussian is nowhere locally constant.

Formalization notes:
* `Space d` is real Euclidean d-space with its Lebesgue measure, with positive
  dimension as in the source's assertion of decay at infinity.
* `MemLp v p volume` is the Lᵖ condition, and nonzero means the Lᵖ class differs
  from zero, expressed by negating almost-everywhere equality to the zero
  function. The modulus of a complex input includes the
  real-valued case.
* The positive Gaussian coefficient is normalized by its Lebesgue integral.
  The conclusion excludes constancy on every open ball of positive radius.
-/

namespace OMA.S_mo_437639

open MeasureTheory
open scoped ENNReal

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def gaussian {d : ℕ} (c : ℝ) (x : Space d) : ℝ :=
  c * Real.exp (-‖x‖ ^ 2)

noncomputable def smoothing {d : ℕ} (c : ℝ) (v : Space d → ℂ) (x : Space d) : ℝ :=
  ∫ y, ‖v y‖ * gaussian c (x - y)

theorem main : ∀ (d : ℕ), 0 < d → ∀ (p : ℝ≥0∞), 1 ≤ p → p < ∞ →
    ∀ (v : Space d → ℂ), MemLp v p volume → ¬ (v =ᵐ[volume] 0) →
    ∀ (c : ℝ), 0 < c → (∫ x : Space d, gaussian c x) = 1 →
    ∀ (a : Space d) (r : ℝ), 0 < r →
      ∃ x ∈ Metric.ball a r, smoothing c v x ≠ smoothing c v a := by
  sorry

end OMA.S_mo_437639
