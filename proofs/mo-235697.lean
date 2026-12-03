import OMAStatements.S_mo_235697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235697.main := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro c r hneg hpos
  have h := abs_sub_le (-10 : ℝ) c 10
  rw [abs_sub_comm c 10] at h
  norm_num at h
  linarith
