import Mathlib

/-!
# A zeta function with simultaneous shifts under differentiation

Source: https://mathoverflow.net/questions/376515

The question asks for a zeta function whose derivative in an auxiliary parameter equals the
function with several exponents shifted by integers, multiplied by a rational polynomial.

Formalization notes:
* An explicit bivariate zeta series is obtained from the positive integer bases `n` and the
  Hurwitz bases `n + p`. Its two weights are `(s + t) / 2` and `(s - t) / 4`. They are independent
  linear combinations of the two complex exponents.
* The series starts at `n = 1`, represented by the Lean index plus one. Powers use the principal
  complex logarithm. The parameter `p` ranges over the open right half-plane.
* The domain has `Re((s + t) / 2) ≥ 0` and `Re((s + t) / 2 + (s - t) / 4) > 1`. The theorem
  includes absolute convergence on this domain. It gives shifts `(1, 1)` and the rational
  polynomial `-(s + t) / 2` in the source equation.
-/

namespace OMA.S_mo_376515

noncomputable def term (a b p : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1) ^ (-b) * ((n : ℂ) + 1 + p) ^ (-a)

noncomputable def zeta (s t p : ℂ) : ℂ :=
  ∑' n : ℕ, term ((s + t) / 2) ((s - t) / 4) p n

theorem main : ∀ s t p : ℂ,
    let a := (s + t) / 2
    let b := (s - t) / 4
    0 ≤ a.re → 1 < (a + b).re → 0 < p.re →
    Summable (fun n : ℕ => ‖term a b p n‖) ∧
      HasDerivAt (zeta s t) (-a * zeta (s + 1) (t + 1) p) p := by
  sorry

end OMA.S_mo_376515
