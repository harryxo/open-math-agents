import OMAStatements.S_mo_424040
import Mathlib

namespace OMA.P_mo_424040

open OMA.S_mo_424040

theorem c1 : count 1 = 1 := by decide +kernel
theorem c2 : count 2 = 1 := by decide +kernel
theorem c3 : count 3 = 1 := by decide +kernel
theorem c4 : count 4 = 2 := by decide +kernel
theorem c5 : count 5 = 3 := by decide +kernel
theorem c6 : count 6 = 6 := by decide +kernel
theorem c7 : count 7 = 11 := by decide +kernel

end OMA.P_mo_424040

theorem OMA.solution : type_of% @OMA.S_mo_424040.main := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  obtain ⟨h1, h7⟩ := hn
  interval_cases n
  · exact OMA.P_mo_424040.c1
  · exact OMA.P_mo_424040.c2
  · exact OMA.P_mo_424040.c3
  · exact OMA.P_mo_424040.c4
  · exact OMA.P_mo_424040.c5
  · exact OMA.P_mo_424040.c6
  · exact OMA.P_mo_424040.c7
