import OMAStatements.S_mo_193974
import Mathlib

open OMA.S_mo_193974

namespace OMA.P_mo_193974

theorem sin_three_tenths : Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) = (1 + √5) / 4 := by
  rw [← Real.cos_pi_div_five, ← Real.cos_pi_div_two_sub]
  congr 1
  push_cast
  ring

theorem sin_one_tenth : Real.sin (Real.pi * ((1 / 10 : ℚ) : ℝ)) = (√5 - 1) / 4 := by
  have h : Real.sin (Real.pi * ((1 / 10 : ℚ) : ℝ)) = Real.cos (2 * (Real.pi / 5)) := by
    rw [← Real.cos_pi_div_two_sub]
    congr 1
    push_cast
    ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

end OMA.P_mo_193974

theorem OMA.solution : type_of% @OMA.S_mo_193974.main := by
  intro H
  have key := H (1 / 10) (3 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_
  · norm_num at key
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨![-1, 1, -1 / 2], ?_, 0, by simp⟩
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [OMA.P_mo_193974.sin_one_tenth, OMA.P_mo_193974.sin_three_tenths]
  simp only [Rat.smul_def]
  push_cast
  ring
