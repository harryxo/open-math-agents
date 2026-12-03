import OMAStatements.S_mo_83084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc hb
  have hρ : (b / (Real.sqrt a * Real.sqrt c)) ^ 2 ≤ 1 := by
    rw [div_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]
    exact (div_le_one (mul_pos ha hc)).2 hb
  exact ⟨(sq_le_one_iff_abs_le_one _).mp hρ, sub_nonneg.mpr hρ⟩
