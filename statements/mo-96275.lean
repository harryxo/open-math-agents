import Mathlib

/-!
# Smallest Laplacian eigenvalue of an equitable quotient

Source: https://mathoverflow.net/questions/96275

The question asks when the smallest eigenvalue of an equitable partition matrix
agrees with the smallest eigenvalue of the original graph matrix. The source
answer gives the ordinary Laplacian case for every finite nonempty simple graph.
Both smallest eigenvalues are zero.

Formalization notes:
* A surjective map from vertices to classes indexes the nonempty parts of the
  partition. The quotient matrix intertwines the original Laplacian with pulling
  back functions on classes. On the coordinate vectors this says that the row
  sums into each class give the corresponding quotient entries.
* Spectra are computed over ℂ. To express smallest eigenvalue zero, the statement
  requires zero in each spectrum and every spectral value to be a nonnegative
  real number.
-/

open Matrix

namespace OMA.S_mo_96275

def HasLeastEigenvalueZero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  0 ∈ spectrum ℂ A ∧ ∀ z ∈ spectrum ℂ A, ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ)

theorem main : ∀ (n m : ℕ), 0 < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (c : Fin n → Fin m), Function.Surjective c →
    ∀ B : Matrix (Fin m) (Fin m) ℂ,
      (∀ x : Fin m → ℂ, G.lapMatrix ℂ *ᵥ (x ∘ c) = (B *ᵥ x) ∘ c) →
      HasLeastEigenvalueZero (G.lapMatrix ℂ) ∧ HasLeastEigenvalueZero B := by
  sorry

end OMA.S_mo_96275
