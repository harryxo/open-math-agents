import OMAStatements.S_mo_467019
import Mathlib

namespace OMA.P_mo_467019

open OMA.S_mo_467019 (u)

private theorem firstDeriv (x : ℝ) :
    HasDerivAt u (2 * x * u x) x := by
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id' x).fun_pow 2)
  unfold u
  simpa only [mul_comm (Real.exp (x ^ 2)) (2 * x)] using hpow.exp

private theorem negSecondDeriv (x : ℝ) :
    -(deriv (deriv u) x) = -(2 + 4 * x^2) * u x := by
  have h : deriv u = fun y => 2 * y * u y :=
    funext fun y => (firstDeriv y).deriv
  have h₂ : HasDerivAt (fun y : ℝ => 2 * y * u y)
      (2 * u x + 2 * x * (2 * x * u x)) x :=
    (hasDerivAt_const_mul (x := x) (2 : ℝ)).mul (firstDeriv x)
  rw [h, h₂.deriv]
  ring

end OMA.P_mo_467019

theorem OMA.solution : type_of% @OMA.S_mo_467019.main := by
  have hs : ContDiff ℝ ⊤ (fun x : ℝ => x ^ 2) := contDiff_id.pow 2
  have h₂ : ContDiff ℝ ⊤ (fun _ : ℝ => (2 : ℝ)) := contDiff_const
  have h₄ : ContDiff ℝ ⊤ (fun _ : ℝ => (4 : ℝ)) := contDiff_const
  refine ⟨hs.exp, (h₂.add (h₄.mul hs)).neg, OMA.P_mo_467019.negSecondDeriv, ?_⟩
  rintro ⟨c, hc⟩
  have eqAt (x : ℝ) : c = -(2 + 4 * x^2) :=
    mul_right_cancel₀ (Real.exp_ne_zero _) ((hc x).symm.trans (OMA.P_mo_467019.negSecondDeriv x))
  have h0 := eqAt 0
  have h1 := eqAt 1
  norm_num at h0 h1
  linarith
