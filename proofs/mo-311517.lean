import OMAStatements.S_mo_311517
import Mathlib

namespace OMA.P_mo_311517

private theorem candidate_is_root (B C x : ℤ) (hx : x ^ 2 + B * x + C = 0) :
    let q := (Int.sqrt (B ^ 2 - 4 * C) - B) / 2
    q ^ 2 + B * q + C = 0 := by
  let q := (Int.sqrt (B ^ 2 - 4 * C) - B) / 2
  change q ^ 2 + B * q + C = 0
  have hdiscriminant : B ^ 2 - 4 * C = (2 * x + B) * (2 * x + B) := by
    linear_combination -4 * hx
  have hsqrt : Int.sqrt (B ^ 2 - 4 * C) = |2 * x + B| := by
    rw [hdiscriminant, Int.sqrt_eq, Int.natCast_natAbs]
  rcases le_or_gt 0 (2 * x + B) with hnonneg | hneg
  · have hq : q = x := by
      dsimp [q]
      rw [hsqrt, abs_of_nonneg hnonneg]
      omega
    rwa [hq]
  · have hq : q = -B - x := by
      dsimp [q]
      rw [hsqrt, abs_of_neg hneg]
      omega
    rw [hq]
    linear_combination hx

end OMA.P_mo_311517

theorem OMA.solution : type_of% @OMA.S_mo_311517.main := by
  intro a b c d e f g _ _ _ _ _ _
  dsimp only
  intro _ y z
  constructor
  · rintro ⟨x, hx⟩
    unfold OMA.S_mo_311517.equation at hx ⊢
    unfold OMA.S_mo_311517.candidate
    simpa only [mul_assoc] using
      OMA.P_mo_311517.candidate_is_root (a * y + b * z + c) ((d * y + e) * (f * z + g)) x hx
  · intro h
    exact ⟨_, h⟩
