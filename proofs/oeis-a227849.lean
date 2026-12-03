import OMAStatements.S_oeis_a227849
import Mathlib

open OMA.S_oeis_a227849 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227849.main := by
  intro n
  unfold a
  split <;> omega
