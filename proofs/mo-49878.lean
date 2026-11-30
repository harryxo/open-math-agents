import OMAStatements.S_mo_49878
import Mathlib

namespace OMA.P_mo_49878

open OMA.S_mo_49878

theorem partA : (Am 7).mulVec ![(1 : ℚ), 1, 2, 8, 56, 608, 9440] = Pi.single 0 1 := by
  decide +kernel

theorem partB : (Bm 8).mulVec ![(1 : ℚ), 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15] =
    Pi.single 0 1 := by
  decide +kernel

theorem partC : ∀ i : Fin 8, (![(1 : ℚ), 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15] i) *
    (((i : ℕ) + 1).factorial : ℚ) = ![(1 : ℚ), 1, 2, 8, 64, 960, 24576, 989184] i := by
  decide +kernel

end OMA.P_mo_49878

theorem OMA.solution : type_of% @OMA.S_mo_49878.main :=
  ⟨OMA.P_mo_49878.partA, OMA.P_mo_49878.partB, OMA.P_mo_49878.partC⟩
