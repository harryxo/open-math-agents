import Mathlib

/-!
Kernels of states on C⋆-algebras

Source: https://mathoverflow.net/questions/413331
Credit: @harryxo

For a unital complex C⋆-algebra and a linear subspace missing the unit, the
question asks for existence and uniqueness criteria for a normalized state
whose kernel contains the subspace.

Formalization notes
* A normalized state is a contractive complex-linear functional taking the
  unit to one, the usual equivalent norm characterization of a state.
* The subspace is an arbitrary complex submodule. No closedness hypothesis
  is needed. Vanishing on it expresses containment in the kernel.
* The existence criterion says every vector in the subspace is at distance
  at least one from the unit. The uniqueness criterion checks that the norm
  inequalities for adding one more prescribed value have exactly one
  solution for every element of the algebra.
* The theorem states both criteria in both directions.
-/

namespace OMA.S_mo_413331

universe u

def StateVanishing {A : Type*} [CStarAlgebra A] (W : Submodule ℂ A)
    (f : A →L[ℂ] ℂ) : Prop :=
  f 1 = 1 ∧ ‖f‖ ≤ 1 ∧ ∀ w ∈ W, f w = 0

def AdmissibleValue {A : Type*} [CStarAlgebra A] (W : Submodule ℂ A)
    (a : A) (z : ℂ) : Prop :=
  ∀ w ∈ W, ∀ c d : ℂ, ‖c + d * z‖ ≤ ‖w + c • (1 : A) + d • a‖

theorem main :
    ∀ (A : Type u) [CStarAlgebra A] (W : Submodule ℂ A), (1 : A) ∉ W →
      ((∃ f : A →L[ℂ] ℂ, StateVanishing W f) ↔ ∀ w ∈ W, 1 ≤ ‖(1 : A) - w‖) ∧
      ((∃! f : A →L[ℂ] ℂ, StateVanishing W f) ↔ ∀ a : A, ∃! z, AdmissibleValue W a z) := by
  sorry

end OMA.S_mo_413331
