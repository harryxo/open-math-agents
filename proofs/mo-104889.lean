import OMAStatements.S_mo_104889
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_104889.main := by
  intro n
  unfold OMA.S_mo_104889.Q
  constructor <;> ring
