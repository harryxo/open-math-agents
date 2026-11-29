import Mathlib

/-!
# An upper bound for a tilted Gaussian expectation

Source: https://mathoverflow.net/questions/140407

For positive parameters λ and η, the question asks for an upper bound on the
ratio of the integral of $u(x)e^{-\eta u(x)}e^{-\lambda x^2/2}$ to the integral
of $e^{-\eta u(x)}e^{-\lambda x^2/2}$. The function is real-valued, vanishes at
a specified point $h$, and has Lipschitz constant at most $L$.

Formalization notes:
* Both integrals are over the whole real line with Lebesgue measure.
* `LipschitzWith L u` expresses the given bound on the Lipschitz constant.
* `bound` depends only on the four fixed parameters. The pointwise bound over
  admissible functions bounds their supremum as requested.
* The statement also verifies integrability and positivity of the denominator,
  which give the ratio its usual meaning.
-/

namespace OMA.S_mo_140407

open MeasureTheory

noncomputable def density (lam η : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-η * u x) * Real.exp (-(lam / 2) * x ^ 2)

noncomputable def bound (lam η h : ℝ) (L : NNReal) : ℝ :=
  Real.sqrt (Real.pi / (lam / 2)) /
    (η * (Real.exp (-η * L * (1 + |h|)) * Real.sqrt (Real.pi / (lam / 2 + η * L))))

theorem main :
    ∀ (lam η : ℝ), 0 < lam → 0 < η → ∀ (h : ℝ) (L : NNReal) (u : ℝ → ℝ),
      u h = 0 → LipschitzWith L u →
        Integrable (density lam η u) ∧ Integrable (fun x => u x * density lam η u x) ∧
        0 < (∫ x, density lam η u x) ∧
        (∫ x, u x * density lam η u x) / (∫ x, density lam η u x) ≤ bound lam η h L := by
  sorry

end OMA.S_mo_140407
