import Mathlib

/-!
# About Rényi entropy: the density matrix representation

Source: https://mathoverflow.net/questions/234864

The first question asks whether the sum of the order-α powers of the probabilities
in the Rényi entropy of a finite joint distribution is the trace of the order-α
power of a density matrix.

Formalization notes:
* A finite type indexes the joint outcomes. The real weights are nonnegative and sum to one.
  This models any finite joint distribution, including distributions with zero-weight outcomes.
* The order α is positive. The trace question still makes sense at order one, where the
  sum of the probabilities is one.
* A density matrix is a positive semidefinite complex matrix of trace one. Its real power
  is the one from continuous functional calculus.
* The question about relations for graphical models is a separate question.
-/

open scoped MatrixOrder ComplexOrder

namespace OMA.S_mo_234864

theorem main : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i = 1) → ∀ α : ℝ, 0 < α →
    ∃ ρ : Matrix ι ι ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (CFC.rpow ρ α).trace = (↑(∑ i, p i ^ α) : ℂ) := by
  sorry

end OMA.S_mo_234864
