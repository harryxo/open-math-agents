import OMAStatements.S_mo_400612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  intro n m hn hn25 hm hdvd
  by_contra h
  have hmn : m ≤ n := by omega
  interval_cases n <;> interval_cases m <;> revert hdvd <;> decide
