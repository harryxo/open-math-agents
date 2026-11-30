import Mathlib

/-!
# Integral identity for critical points of the Ginzburg-Landau functional

Source: https://mathoverflow.net/questions/440715
Credit: @harryxo

The question asks for the vanishing boundary flux of `|v|² ∂ν φ` on a bad disk, where
`v = |v| exp(iφ)` is a critical point of the planar non-magnetic Ginzburg–Landau energy.
The phase need only be defined locally near the circle. The theorem `main` asserts that this
flux is zero. A disproof would give a critical point and a disk satisfying these hypotheses
with nonzero flux.

Formalization notes

* The complex plane carries its Euclidean metric, and all derivatives are real derivatives.
  The two Cartesian directions are `1` and `Complex.I`.
* A classical critical point is expressed by its interior Euler–Lagrange equation
  `Δv + (1 - |v|²) v / ε² = 0`. We retain the star-shaped domain, positive `ε`, and
  a disk of radius `C * ε` whose boundary lies in the region where `|v| ≥ 1/2`.
* For `z = circleMap c r t`, the outward unit normal is `(z - c) / r` and arc length
  is `r dt`. Thus the phase flux integrand including arc length is
  `Im(conj(v(z)) Dv(z)(z - c))`. This identity follows locally by differentiating the
  polar expression for `v` and is independent of the choice of phase.
-/

open Complex ComplexConjugate Metric Set

namespace OMA.S_mo_440715

noncomputable def planarLaplacian (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ (fderiv ℝ v) z 1 1 + fderiv ℝ (fderiv ℝ v) z I I

noncomputable def phaseFlux (v : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℝ :=
  ∫ t in 0..(2 * Real.pi),
    (conj (v (circleMap c r t)) * fderiv ℝ v (circleMap c r t) (circleMap c r t - c)).im

theorem main : ∀ (G : Set ℂ) (v : ℂ → ℂ) (ε : ℝ) (c : ℂ) (C : ℝ),
    IsOpen G → (∃ a ∈ G, StarConvex ℝ a G) → ContDiffOn ℝ 2 v G →
    0 < ε → (∀ z ∈ G, planarLaplacian v z +
      (((1 - normSq (v z)) / ε ^ 2 : ℝ) : ℂ) * v z = 0) →
    0 < C → closedBall c (C * ε) ⊆ G → (∀ z ∈ sphere c (C * ε), (1 / 2 : ℝ) ≤ ‖v z‖) →
    phaseFlux v c (C * ε) = 0 := by
  sorry

end OMA.S_mo_440715
