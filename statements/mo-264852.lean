import Mathlib

/-!
Determining whether a Schur complement is invertible

Source: https://mathoverflow.net/questions/264852
Credit: @harryxo

The question seeks an invertibility test for the Schur complement
`A + BC⁻¹Bᵀ` of the lower right block of the symmetric saddle-point
matrix with blocks `A`, `B`, `Bᵀ`, and `-C`. The test should avoid forming `C⁻¹`.

Formalization notes
* `Fin n` and `Fin m` index the real blocks of the given sizes.
  `Matrix.PosSemidef` includes symmetry over the reals. The inverse in the
  question presupposes that `C` is invertible, expressed by `IsUnit C`.
* The test is whether the vertically stacked matrix with blocks `A` and
  `Bᵀ` has full column rank. This is written as injectivity of
  its action on a column vector. The rank test applies to all sparsity patterns.
* `main` states that the test returns true exactly for an invertible Schur
  complement. A disproof would give input blocks on which the test disagrees.
-/

namespace OMA.S_mo_264852

open Matrix

theorem main :
    ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
      (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin m) ℝ),
      A.PosSemidef → C.PosSemidef → IsUnit C →
      (IsUnit (A + B * C⁻¹ * Bᵀ) ↔
        Function.Injective (fun x : Fin n → ℝ => (A *ᵥ x, Bᵀ *ᵥ x))) := by
  sorry

end OMA.S_mo_264852
