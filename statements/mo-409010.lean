import Mathlib

/-!
# Approximation of a linear functional with a fixed polar bound

Source: https://mathoverflow.net/questions/409010

Let $X$ be a locally convex complex vector space, $T$ a compact balanced convex
set, and $B$ a barrel. Suppose that a complex linear functional $f$ is
continuous on $T$ and bounded by one in modulus on $B$. The question asks
whether $f$ can be approximated uniformly on $T$ by continuous complex
linear functionals with the same bound on $B$.

Formalization notes:
* The real scalar action is the restriction of the complex scalar action,
  expressed by the scalar tower. Convexity and local convexity use real scalars.
  Balancedness and absorbency use complex scalars.
* A barrel is a closed, balanced, convex, absorbent set.
* The polar bound is the pointwise modulus bound on the barrel. A common
  bound strictly below the requested tolerance expresses the strict
  supremum bound on $T$, with a vacuous error constraint when $T$ is empty.
-/

namespace OMA.S_mo_409010

universe u

theorem main : ∀ (X : Type u) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [Module ℂ X] [ContinuousSMul ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
    [LocallyConvexSpace ℝ X] (T B : Set X),
    IsCompact T → Convex ℝ T → Balanced ℂ T →
    IsClosed B → Convex ℝ B → Balanced ℂ B → Absorbent ℂ B →
    ∀ (f : X →ₗ[ℂ] ℂ), ContinuousOn f T → (∀ x ∈ B, ‖f x‖ ≤ 1) →
    ∀ ε : ℝ, 0 < ε →
    ∃ g : X →L[ℂ] ℂ, (∀ x ∈ B, ‖g x‖ ≤ 1) ∧
      ∃ r : ℝ, r < ε ∧ ∀ x ∈ T, ‖f x - g x‖ ≤ r := by
  sorry

end OMA.S_mo_409010
