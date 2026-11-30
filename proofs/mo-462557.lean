import OMAStatements.S_mo_462557
import Mathlib

namespace OMA.P_mo_462557

open OMA.S_mo_462557

def w : Fin 7 → Point :=
  ![(-3/2, -1, 1/2), (3/2, 1, -1/2), (-1, 1, 2), (2, -1/2, 1/2), (-1, 1, -1), (3/2, 1, 3/2),
    (-3/2, -1, 1/2)]

end OMA.P_mo_462557

theorem OMA.solution : type_of% @OMA.S_mo_462557.main := by
  refine ⟨OMA.P_mo_462557.w, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z
  · exact ⟨0, 1/2, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨5, 1/2, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨4, 2/5, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨1, 3/5, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨3, 1/3, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨2, 2/3, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨1, 1/5, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨4, 4/5, by norm_num, by norm_num, by decide +kernel⟩
