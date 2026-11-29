import OMAStatements.S_mo_258258
import Mathlib

namespace OMA.P_mo_258258

open OMA.S_mo_258258

set_option maxRecDepth 100000 in
theorem c11 : count 1 1 = 2 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c22 : count 2 2 = 10 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c23 : count 2 3 = 24 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33 : count 3 3 = 264 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c34 : count 3 4 = 1608 := by decide +kernel

end OMA.P_mo_258258

theorem OMA.solution : type_of% @OMA.S_mo_258258.main := by
  exact ⟨OMA.P_mo_258258.c11, OMA.P_mo_258258.c22, OMA.P_mo_258258.c23,
    OMA.P_mo_258258.c33, OMA.P_mo_258258.c34⟩
