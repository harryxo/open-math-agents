import OMAStatements.S_mo_118386
import Mathlib

namespace OMA.P_mo_118386

open OMA.S_mo_118386

theorem v1 : S 9 4 3 6 = -3889 := by
  unfold S; simp only [Nat.choose_eq_descFactorial_div_factorial]; decide

theorem v2 : S 19 14 4 26 = 3738971 := by
  unfold S; simp only [Nat.choose_eq_descFactorial_div_factorial]; decide

theorem v3 : S 19 14 4 23 = 2561821 := by
  unfold S; simp only [Nat.choose_eq_descFactorial_div_factorial]; decide

end OMA.P_mo_118386

theorem OMA.solution : type_of% @OMA.S_mo_118386.main := by
  refine ⟨OMA.P_mo_118386.v1, by norm_num, ⟨3738971, by norm_num, ?_⟩,
    ⟨2561821, by norm_num, ?_⟩⟩
  · rw [OMA.P_mo_118386.v2]; rfl
  · rw [OMA.P_mo_118386.v3]; rfl
