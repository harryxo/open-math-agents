import OMAStatements.S_mo_450524
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_450524.main := by
  intro Ω _ μ _ Z ell t x y
  have hcancel (ω : Ω) :
      (Real.exp (-ell * t) * x + Z ω) - (Real.exp (-ell * t) * y + Z ω) =
      Real.exp (-ell * t) * (x - y) := by ring
  simp only [hcancel, abs_mul, abs_of_pos (Real.exp_pos _), integral_const,
    probReal_univ, one_smul]
