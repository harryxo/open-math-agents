import Mathlib

/-!
# Pascal's theorem for a cyclic spherical hexagon

Source: https://mathoverflow.net/questions/304377

The first question asks for a proof of Pascal's theorem for six vertices on a
circle on the sphere. The three intersections of opposite side great circles
lie on a common great circle.

Formalization notes:
* The sphere is the unit sphere in ℝ³. A spherical circle has a center in its
  affine plane and two orthogonal in-plane radius vectors of the same positive
  length. The center is perpendicular to these vectors. Unit circle coordinates
  in this plane parametrize the six vertices in the order of the hexagon.
* Each side great circle has normal given by the cross product of its endpoints.
  Crossing the normals of opposite sides gives a direction of their intersection.
  The nonzero condition means those intersections are defined. Either antipodal
  point in each intersection gives the same great-circle collinearity test.
* The scalar triple product vanishes exactly when the three intersection
  directions lie in a common plane through the sphere's center.
-/

open Matrix

namespace OMA.S_mo_304377

def OnSphericalCircle (p : Fin 6 → Fin 3 → ℝ) : Prop :=
  ∃ c u v : Fin 3 → ℝ,
    c ⬝ᵥ u = 0 ∧ c ⬝ᵥ v = 0 ∧ u ⬝ᵥ v = 0 ∧
      u ⬝ᵥ u = v ⬝ᵥ v ∧ 0 < u ⬝ᵥ u ∧ c ⬝ᵥ c + u ⬝ᵥ u = 1 ∧
      ∀ i, ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ p i = c + x • u + y • v

def oppositeIntersections (p : Fin 6 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![(p 0 ⨯₃ p 1) ⨯₃ (p 3 ⨯₃ p 4),
    (p 1 ⨯₃ p 2) ⨯₃ (p 4 ⨯₃ p 5),
    (p 2 ⨯₃ p 3) ⨯₃ (p 5 ⨯₃ p 0)]

theorem main : ∀ p : Fin 6 → Fin 3 → ℝ,
    Function.Injective p → OnSphericalCircle p →
    (∀ i, oppositeIntersections p i ≠ 0) →
    oppositeIntersections p 0 ⬝ᵥ
      (oppositeIntersections p 1 ⨯₃ oppositeIntersections p 2) = 0 := by
  sorry

end OMA.S_mo_304377
