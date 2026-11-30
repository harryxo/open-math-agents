import Mathlib

/-!
# Tangent lines to the Gauss image of a space curve lie in the Klein quadric

Source: https://mathoverflow.net/questions/444650
Credit: @harryxo

Given a smooth complex projective space curve, take the curve of its tangent
lines in the Plücker embedding of the Grassmannian. The question asks for a
purely algebraic proof that every tangent line to this image lies in the
Klein quadric, assuming the Gauss map is an isomorphism onto its image.

Formalization notes:
* At each point a smooth complex algebraic curve has completed local ring
  `ℂ⟦X⟧`. A homogeneous lift in a projective chart has four formal coordinate
  series `v i`. The statement quantifies over all such formal coordinates.
* The Plücker coordinates of the Gauss map are the two-by-two minors of
  the rows `v` and its formal derivative. Under the source hypothesis on
  the Gauss map, this lift and its derivative give two independent
  homogeneous vectors at the point. They span the tangent line to the
  image. The constant coefficient evaluates at the formal chart origin.
* A point on that line has homogeneous coordinates `tangentLift v a b`.
  The six upper-triangular entries are the Plücker coordinates. The
  homogeneous quadric equation is also valid for a zero representative.
* The union of the tangent lines satisfies the equation if it does so
  pointwise. The quadric is Zariski closed, so it also contains the
  closure of this union.
-/

open scoped PowerSeries

namespace OMA.S_mo_444650

/-- A lift of the Gauss map in Plücker coordinates. -/
noncomputable def gaussLift (v : Fin 4 → ℂ⟦X⟧) (i j : Fin 4) : ℂ⟦X⟧ :=
  v i * PowerSeries.derivative ℂ (v j) - v j * PowerSeries.derivative ℂ (v i)

/-- Vectors spanning the projective tangent line to the Gauss image at the chart origin. -/
noncomputable def tangentLift (v : Fin 4 → ℂ⟦X⟧) (a b : ℂ) (i j : Fin 4) : ℂ :=
  a * PowerSeries.constantCoeff (gaussLift v i j) +
    b * PowerSeries.constantCoeff (PowerSeries.derivative ℂ (gaussLift v i j))

/-- The equation of the Klein quadric in the six Plücker coordinates. -/
noncomputable def kleinForm (p : Fin 4 → Fin 4 → ℂ) : ℂ :=
  p 0 1 * p 2 3 - p 0 2 * p 1 3 + p 0 3 * p 1 2

theorem main : ∀ (v : Fin 4 → ℂ⟦X⟧),
    LinearIndependent ℂ ![tangentLift v 1 0, tangentLift v 0 1] →
    ∀ a b : ℂ, kleinForm (tangentLift v a b) = 0 := by
  sorry

end OMA.S_mo_444650
