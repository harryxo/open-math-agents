import OMAStatements.S_mo_237986
import Mathlib

namespace OMA.P_mo_237986

open OMA.S_mo_237986

private lemma exp_mul_deriv (c x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (c * t)) (Real.exp (c * x) * c) x :=
  (hasDerivAt_const_mul c).exp

private lemma left_deriv (x : ℝ) : deriv L x = Real.exp (2 * x) := by
  have h : HasDerivAt L (Real.exp (2 * x) * 2 / 2) x :=
    (exp_mul_deriv 2 x).div_const 2
  rw [h.deriv]
  ring

private lemma right_deriv (x : ℝ) : deriv R x = Real.exp (-2 * x) := by
  have h : HasDerivAt R (0 - Real.exp (-2 * x) * (-2) / 2) x :=
    (hasDerivAt_const x (1 : ℝ)).sub ((exp_mul_deriv (-2) x).div_const 2)
  rw [h.deriv]
  ring

private lemma left_second (x : ℝ) : deriv (deriv L) x = Real.exp (2 * x) * 2 := by
  rw [show deriv L = _ from funext left_deriv]
  exact (exp_mul_deriv 2 x).deriv

private lemma right_second (x : ℝ) : deriv (deriv R) x = Real.exp (-2 * x) * (-2) := by
  rw [show deriv R = _ from funext right_deriv]
  exact (exp_mul_deriv (-2) x).deriv

end OMA.P_mo_237986

open OMA.S_mo_237986 OMA.P_mo_237986 in
theorem OMA.solution : type_of% @OMA.S_mo_237986.main := by
  intro x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [left_second]
    unfold L
    ring
  · rw [right_second]
    unfold R
    ring
  · norm_num [L, R]
  · simp [left_deriv, right_deriv]
  · norm_num [left_second]
  · norm_num [right_second]
