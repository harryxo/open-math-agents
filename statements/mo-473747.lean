import Mathlib

/-!
# Doran's directional-derivative formula for the matrix trace

Source: https://mathoverflow.net/questions/473747
Reference: https://doi.org/10.17863/CAM.16148

The question asks for a derivation from Doran's geometric-algebra definition
of the trace, equation (5.13), to the matrix trace.

Formalization notes:
* The vector space is real and has a finite basis b. The symmetric pairing
  is encoded by the linear equivalence taking each vector to its associated
  covector, so the pairing is nondegenerate and can have any signature.
* The reciprocal vector for index i is the inverse image of the i-th
  coordinate covector of b. Its pairing with b j is the Kronecker delta.
* Equations (5.2) and (5.3) express the vector derivative using derivatives
  along the basis directions. In (5.13) the dot product contracts each
  vector-valued derivative with the reciprocal vector. On two vectors
  this Clifford dot product is the scalar bilinear pairing.
* The derivative along b i at a is the scalar-parameter derivative at zero
  of t ↦ f (a + t • b i). The norm gives the finite-dimensional topology.
  The right-hand side is the trace of the matrix of f in b.
-/

namespace OMA.S_mo_473747

theorem main : ∀ {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis ι ℝ E) (pairing : E ≃ₗ[ℝ] Module.Dual ℝ E)
    (_symmetric : ∀ x y : E, pairing x y = pairing y x)
    (f : E →ₗ[ℝ] E) (a : E),
    (∑ i, pairing (pairing.symm (b.coord i)) (deriv (fun t : ℝ => f (a + t • b i)) 0)) =
      Matrix.trace (LinearMap.toMatrix b b f) := by
  sorry

end OMA.S_mo_473747
