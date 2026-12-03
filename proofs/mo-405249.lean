import OMAStatements.S_mo_405249
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405249.main := by
  intro c t x
  refine ⟨?_, ?_, by ring, by simp⟩
  · have h : HasDerivAt (fun s : ℝ => x - c * s) (-c) t :=
      (hasDerivAt_const_mul c).const_sub x
    have heq : (2 : ℝ) * (x - c * t) * (-c) = -2 * c * (x - c * t) := by ring
    rw [← heq]
    simpa using h.fun_pow 2
  · simpa using ((hasDerivAt_id' x).sub_const (c * t)).fun_pow 2
