import OMAStatements.S_mo_254235
import Mathlib

namespace OMA.P_mo_254235

open Real

private noncomputable def position (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos t, sin t; sin t, -cos t]

private noncomputable def velocity (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-sin t, cos t; cos t, sin t]

-- The position is an involution, so the cubic correction vanishes along this orbit.
private theorem position_sq (t : ℝ) : position t ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [position, pow_two] <;>
    nlinarith [sin_sq_add_cos_sq t]

private theorem position_cube (t : ℝ) : position t ^ 3 = position t := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, position_sq, one_mul]

private theorem derivatives (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s => position s i j) ((velocity t - (position t ^ 3 - position t)) i j) t ∧
    HasDerivAt (fun s => velocity s i j) ((-position t) i j) t := by
  rw [position_cube, sub_self, sub_zero]
  constructor
  · fin_cases i <;> fin_cases j
    · simpa [position, velocity] using hasDerivAt_cos t
    · simpa [position, velocity] using hasDerivAt_sin t
    · simpa [position, velocity] using hasDerivAt_sin t
    · change HasDerivAt (-cos) (sin t) t
      simpa only [neg_neg] using (hasDerivAt_cos t).neg
  · fin_cases i <;> fin_cases j
    · change HasDerivAt (-sin) (-cos t) t
      exact (hasDerivAt_sin t).neg
    · simpa [position, velocity] using hasDerivAt_cos t
    · simpa [position, velocity] using hasDerivAt_cos t
    · simpa [position, velocity] using hasDerivAt_sin t

end OMA.P_mo_254235

open OMA.P_mo_254235 Real

theorem OMA.solution : type_of% @OMA.S_mo_254235.main := by
  refine ⟨position, velocity, 2 * π, by positivity, ?_, ?_, ?_, derivatives, ?_⟩
  · intro t
    simp [position, cos_add_two_pi, sin_add_two_pi]
  · intro t
    simp [velocity, cos_add_two_pi, sin_add_two_pi]
  · refine ⟨0, π, ?_⟩
    intro h
    have h00 := congrArg (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ =>
      p.1 0 0) h
    norm_num [position, cos_pi] at h00
  · intro t h
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hs : sin t = 0 := h.1 h01
    have hc : cos t = 0 := h.2 h01
    simpa [hs, hc] using sin_sq_add_cos_sq t
