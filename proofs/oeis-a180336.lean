import OMAStatements.S_oeis_a180336
import Mathlib

open OMA.S_oeis_a180336

theorem OMA.solution : type_of% @OMA.S_oeis_a180336.main := by
  change A ^ 3 + B ^ 3 + C ^ 3 = 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0
  decide
