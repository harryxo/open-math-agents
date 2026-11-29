import OMAStatements.S_mo_149612
import Mathlib

namespace OMA.P_mo_149612

theorem key : ∀ a b : ZMod 25,
    a ^ 3 + 3 * a ^ 2 * b - 33 * a * b ^ 2 - 113 * b ^ 3 ≠ 5 ∧
      a ^ 3 + 3 * a ^ 2 * b - 33 * a * b ^ 2 - 113 * b ^ 3 ≠ -5 := by
  decide

theorem cast_cubic (u v : ℤ) :
    ((OMA.S_mo_149612.cubic 1 3 (-33) (-113) u v : ℤ) : ZMod 25) =
      (u : ZMod 25) ^ 3 + 3 * (u : ZMod 25) ^ 2 * v - 33 * (u : ZMod 25) * (v : ZMod 25) ^ 2
        - 113 * (v : ZMod 25) ^ 3 := by
  simp only [OMA.S_mo_149612.cubic]
  push_cast
  ring

end OMA.P_mo_149612

theorem OMA.solution : type_of% @OMA.S_mo_149612.main := by
  refine ⟨by norm_num [OMA.S_mo_149612.hessian], ?_⟩
  rintro ⟨p, q, r, s, ε, -, hε, h⟩
  have h0 := h 0 2
  rw [show p * 0 + q * 2 = q * 2 by ring, show r * 0 + s * 2 = s * 2 by ring] at h0
  have hv : OMA.S_mo_149612.cubic 2 18 36 (-15) 0 2 = -120 := by
    simp [OMA.S_mo_149612.cubic]
  rw [hv] at h0
  have h1 := congrArg (fun z : ℤ => (z : ZMod 25)) h0
  simp only [Int.cast_mul, OMA.P_mo_149612.cast_cubic] at h1
  obtain ⟨k1, k2⟩ := OMA.P_mo_149612.key ((q * 2 : ℤ) : ZMod 25) ((s * 2 : ℤ) : ZMod 25)
  have hc : ((-120 : ℤ) : ZMod 25) = 5 := by decide
  rw [hc] at h1
  rcases hε with rfl | rfl
  · apply k1
    rw [h1]
    push_cast
    ring
  · apply k2
    rw [h1]
    push_cast
    ring
