import OMAStatements.S_mo_393748
import Mathlib

namespace OMA.P_mo_393748
open OMA.S_mo_393748

theorem s1 : (∑ π : Equiv.Perm (Fin 1), maxcyc π) = 1 := by decide +kernel
theorem s2 : (∑ π : Equiv.Perm (Fin 2), maxcyc π) = 3 := by decide +kernel
theorem s3 : (∑ π : Equiv.Perm (Fin 3), maxcyc π) = 13 := by decide +kernel
theorem s4 : (∑ π : Equiv.Perm (Fin 4), maxcyc π) = 67 := by decide +kernel
theorem s5 : (∑ π : Equiv.Perm (Fin 5), maxcyc π) = 411 := by decide +kernel

end OMA.P_mo_393748

theorem OMA.solution : type_of% @OMA.S_mo_393748.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [OMA.P_mo_393748.s1]; norm_num [Nat.factorial]
  · rw [OMA.P_mo_393748.s2]; norm_num [Nat.factorial]
  · rw [OMA.P_mo_393748.s3]; norm_num [Nat.factorial]
  · rw [OMA.P_mo_393748.s4]; norm_num [Nat.factorial]
  · rw [OMA.P_mo_393748.s5]; norm_num [Nat.factorial]
