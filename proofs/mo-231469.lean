import OMAStatements.S_mo_231469
import Mathlib

open OMA.S_mo_231469

theorem OMA.solution : type_of% @OMA.S_mo_231469.main := by
  have hamp : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow]
  have hsq : (fun x : ℝ => (h x) ^ 2) = fun _ => (1 : ℝ) / 2 := by
    funext x
    unfold h
    split
    · exact hamp
    · simpa only [neg_sq] using hamp
  rw [hsq, intervalIntegral.integral_const]
  norm_num [smul_eq_mul]
