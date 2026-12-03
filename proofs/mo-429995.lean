import OMAStatements.S_mo_429995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429995.main := by
  intro n A P Q h k
  rw [Matrix.trace_mul_cycle P (A ^ k) Q, h, one_mul]
