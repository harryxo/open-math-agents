import OMAStatements.S_mo_226848
import Mathlib

namespace OMA.P_mo_226848

theorem part1 (x y z : ℤ) (h : x + y + z ∣ 1 - x * y * z) : Int.gcd (x + y) z = 1 := by
  obtain ⟨k, hk⟩ := h
  apply Int.isCoprime_iff_gcd_eq_one.mp
  exact ⟨k, k + x * y, by linear_combination (-1 : ℤ) * hk⟩

theorem part2 (y z : ℤ) : (y ^ 2 * z + y * z ^ 2 - y - z + 1) + y + z ∣
    1 - (y ^ 2 * z + y * z ^ 2 - y - z + 1) * y * z :=
  ⟨1 - y * z, by ring⟩

end OMA.P_mo_226848

theorem OMA.solution : type_of% @OMA.S_mo_226848.main := by
  refine ⟨fun x y z _ _ _ h => OMA.P_mo_226848.part1 x y z h, ?_⟩
  exact fun y z => OMA.P_mo_226848.part2 y z
