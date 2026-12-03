import OMAStatements.S_mo_124612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t _
  constructor
  · simpa only [mul_comm (Real.exp (-b * t)) (-b)] using
      (hasDerivAt_const_mul (x := t) (-b)).exp
  · intro ht
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp, mul_div_cancel_right₀ _ ht]
