import Mathlib

/-!
# Density of adjoint operators

Source: https://mathoverflow.net/questions/111079
Credit: @harryxo

Given a nonreflexive Banach space $X$, are the second adjoints of bounded operators on $X$
dense among bounded operators on $X^{**}$ in the weak or strong operator topology?

Formalization notes:
* We use real or complex Banach spaces, with the scalar field expressed by `RCLike`.
* The bidual uses two continuous duals. Nonreflexivity means that the canonical isometric
  inclusion into the bidual fails to be surjective.
* The adjoint of a bounded operator is precomposition on continuous functionals.
* The weak operator topology is Mathlib's `ContinuousLinearMapWOT`. The strong operator
  topology is the topology induced by pointwise evaluation into the product of copies of the
  normed codomain.
* The theorem gives the negative answer for both topologies named in the question.
-/

namespace OMA.S_mo_111079

open ContinuousLinearMapWOT

abbrev Bidual (𝕜 X : Type) [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] := StrongDual 𝕜 (StrongDual 𝕜 X)

/-- The Banach-space adjoint acts by precomposition on continuous linear functionals. -/
noncomputable def adjoint {𝕜 X : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X →L[𝕜] X) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X :=
  (ContinuousLinearMap.compL 𝕜 X X 𝕜).flip T

/-- Pointwise convergence in the norm topology on the target. -/
noncomputable def strongOperatorTopology (𝕜 E : Type) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : TopologicalSpace (E →L[𝕜] E) :=
  TopologicalSpace.induced (fun T : E →L[𝕜] E => (T : E → E)) Pi.topologicalSpace

theorem main : ∀ (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X],
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) →
    (¬ Dense (Set.range (fun T : X →L[𝕜] X =>
      (ofCLM (adjoint (adjoint T)) : Bidual 𝕜 X →WOT[𝕜] Bidual 𝕜 X)))) ∧
    (¬ @Dense _ (strongOperatorTopology 𝕜 (Bidual 𝕜 X))
      (Set.range (fun T : X →L[𝕜] X => adjoint (adjoint T)))) := by
  sorry

end OMA.S_mo_111079
