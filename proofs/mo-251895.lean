import OMAStatements.S_mo_251895
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251895.main := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
  · intro h
    exact zero_ne_one (congrFun h 0)
  · intro x
    simp
  · intro v
    simp
