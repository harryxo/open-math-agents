import Mathlib

/-!
# Spectral radius of a product of transpose operators on ℓᵖ

Source: https://mathoverflow.net/questions/368471

For a real semi-infinite matrix A, the question asks how the spectral radius of
AᵀA on ℓᵖ can be bounded in terms of operator norms when both A and Aᵀ act
boundedly on ℓᵖ. The source answer gives the bound rₚ(AᵀA) ≤ ‖Aᵀ‖ₚ‖A‖ₚ.

Formalization notes:
* The space is complex ℓᵖ so that the spectrum uses the usual complex spectrum of
  an operator with real matrix entries. The exponent is a real number at least one.
* Matrix entries are the coordinates of the images of the standard unit vectors.
  A shared real entry at transposed positions specifies both the reality and transpose
  conditions. Continuous linear endomorphisms express boundedness.
* The product is composition, with A applied first. The nonnegative operator
  norms are coerced to the codomain of Mathlib's spectral radius.
-/

open scoped ENNReal NNReal


namespace OMA.S_mo_368471

theorem main : ∀ (p : ℝ) (hp : 1 ≤ p),
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ∀ (A B : lp (fun _ : ℕ => ℂ) (ENNReal.ofReal p) →L[ℂ]
        lp (fun _ : ℕ => ℂ) (ENNReal.ofReal p)),
      (∀ i j : ℕ, ∃ a : ℝ,
        (A (lp.single (ENNReal.ofReal p) j 1)) i = (a : ℂ) ∧
        (B (lp.single (ENNReal.ofReal p) i 1)) j = (a : ℂ)) →
      spectralRadius ℂ (B * A) ≤ ((‖B‖₊ * ‖A‖₊ : ℝ≥0) : ℝ≥0∞) := by
  sorry

end OMA.S_mo_368471
