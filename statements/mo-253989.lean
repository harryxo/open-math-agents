import Mathlib

/-!
# An analytic local right inverse for a closed operator plus an analytic map

Source: https://mathoverflow.net/questions/253989
Credit: @harryxo

Let a closed unbounded linear operator `A` on a Banach space have domain `D`, and
let `b` be analytic on an open set `U`. At a point `x₀ ∈ D ∩ U`, suppose
`A + Db(x₀)` is injective on `D` and has a bounded right inverse with range in
`D`. Does `Φ(x) = Ax + b(x)` have an analytic right inverse on a neighborhood
of `Φ(x₀)` with values in `D ∩ U`?

Formalization notes:
* The scalar field may be real or complex, and the normed space is complete.
* The operator is a linear map from a submodule to the ambient space. Closedness
  is closedness of its graph in the product of the ambient space with itself.
  Noncontinuity for the subspace norm records unboundedness. Density is optional
  in the question.
* The derivative of `b` is taken in the ambient space at a point of its open
  domain. The right inverse is bounded in the ambient norm, with its range and
  right-inverse identity recorded together.
* Analytic maps in Lean are represented by ambient functions with analyticity
  required on their open domains. The conclusion imposes the range and inverse
  identity on the asserted open neighborhood.
-/

namespace OMA.S_mo_253989

universe u v

theorem main : ∀ {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (D : Submodule 𝕜 E) (A : D →ₗ[𝕜] E) (U : Set E) (b : E → E) (x₀ : D)
    (hclosed : IsClosed (Set.range (fun x : D => ((x : E), A x))))
    (hunbounded : ¬ Continuous A)
    (hU : IsOpen U) (hb : AnalyticOnNhd 𝕜 b U) (hx₀ : (x₀ : E) ∈ U)
    (hinjective : Function.Injective (fun x : D => A x + fderiv 𝕜 b x₀ x))
    (hInv : ∃ B : E →L[𝕜] E, ∀ y : E, ∃ hy : B y ∈ D,
      A ⟨B y, hy⟩ + fderiv 𝕜 b x₀ (B y) = y),
    ∃ (V : Set E) (ψ : E → E),
      IsOpen V ∧ A x₀ + b x₀ ∈ V ∧ AnalyticOnNhd 𝕜 ψ V ∧
      ∀ y ∈ V, ∃ hy : ψ y ∈ D, ψ y ∈ U ∧ A ⟨ψ y, hy⟩ + b (ψ y) = y := by
  sorry

end OMA.S_mo_253989
