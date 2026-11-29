import Mathlib

/-!
# Convexity of polylogarithms

Source: https://mathoverflow.net/questions/130352

For every real p ≥ 1, the question conjectures that w ↦ (−Li_p(−exp w))^(1/p)
is convex on the real line. This includes its motivating case p = 5/2.

## Formalization notes

On the negative real axis, −Li_p(−exp w) is the complete Fermi–Dirac
integral of order p − 1 (DLMF 25.12.14 and 25.12.16). We use that
representation with real powers and Lebesgue measure on (0, ∞), and
state convexity for all real w.
-/

namespace OMA.S_mo_130352

open MeasureTheory Set

/-- The real value of −Li_p(−exp w) for p ≥ 1. -/
noncomputable def negPolylogExp (p w : ℝ) : ℝ :=
  (∫ t in Ioi (0 : ℝ), t ^ (p - 1) / (1 + Real.exp (t - w))) / Real.Gamma p

theorem main : ∀ p : ℝ, 1 ≤ p →
    ConvexOn ℝ univ (fun w : ℝ => negPolylogExp p w ^ (1 / p)) := by
  sorry

end OMA.S_mo_130352
