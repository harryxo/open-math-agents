import Mathlib

/-!
# Integral relations among arguments of units in a non-CM field

Source: https://mathoverflow.net/questions/258954
Credit: @harryxo

Can a non-CM number field with at least one complex place and positive unit rank have
a full-rank multiplicatively independent family of units whose normalized complex
arguments satisfy the integral relation in the question?

Formalization notes:
* The unit rank is r₁ + r₂ − 1, where r₂ counts conjugate pairs of nonreal embeddings.
* The embeddings are nonreal and give distinct infinite places. There are r₂ of them,
  so they choose one representative of every conjugate pair.
* Independence means that an integral product of powers equal to one has all exponents
  zero. The tuple of coefficients in the argument relation has at least one nonzero entry.
* Complex absolute value is the complex norm and `Complex.arg` is the principal argument.
  Changing any branch of argument only changes the integers multiplying 2π.
-/

namespace OMA.S_mo_258954

open NumberField InfinitePlace

noncomputable abbrev unitRank (K : Type) [Field K] [NumberField K] :=
  nrRealPlaces K + nrComplexPlaces K - 1

def unitValue {K : Type} [Field K] [NumberField K] (u : (𝓞 K)ˣ) : K :=
  algebraMap (𝓞 K) K u.val

theorem main :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      ¬ IsCMField K ∧ 0 < nrComplexPlaces K ∧ 0 < unitRank K ∧
      ∃ (ε : Fin (unitRank K) → (𝓞 K)ˣ)
        (σ : Fin (nrComplexPlaces K) → K →+* ℂ)
        (m : Fin (unitRank K) → ℤ) (n : Fin (nrComplexPlaces K) → ℤ),
        (∀ a : Fin (unitRank K) → ℤ, (∏ j, ε j ^ a j) = 1 → ∀ j, a j = 0) ∧
        (∀ k, ¬ ComplexEmbedding.IsReal (σ k)) ∧
        Function.Injective (fun k => InfinitePlace.mk (σ k)) ∧
        ((∃ j, m j ≠ 0) ∨ ∃ k, n k ≠ 0) ∧
        ∀ j, 2 * Real.pi * (m j : ℝ) -
          ∑ k, (n k : ℝ) * Complex.arg
            (σ k (unitValue (ε j)) / (‖σ k (unitValue (ε j))‖ : ℂ)) = 0 := by
  sorry

end OMA.S_mo_258954
