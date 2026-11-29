import OMAStatements.S_mo_212389
import Mathlib

namespace OMA.P_mo_212389

open OMA.S_mo_212389

set_option maxRecDepth 100000 in
theorem c2 : count 2 = 3 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3 : count 3 = 8 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4 : count 4 = 11 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5 : count 5 = 22 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6 : count 6 = 31 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7 : count 7 = 58 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8 : count 8 = 83 := by decide +kernel

end OMA.P_mo_212389

theorem OMA.solution : type_of% @OMA.S_mo_212389.main := by
  exact ⟨OMA.P_mo_212389.c2, OMA.P_mo_212389.c3, OMA.P_mo_212389.c4, OMA.P_mo_212389.c5,
    OMA.P_mo_212389.c6, OMA.P_mo_212389.c7, OMA.P_mo_212389.c8⟩
