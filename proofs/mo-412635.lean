import OMAStatements.S_mo_412635
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412635.main := by
  constructor
  · intro x y
    refine ⟨fun t => x + t * (y - x), by simp, by ring, ?_⟩
    intro t
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (y - x)).const_add x
  · intro ρ h x
    exact is_const_of_deriv_eq_zero (fun t => (h x t).differentiableAt)
      (fun t => (h x t).deriv) 1 0
