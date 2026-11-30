import OMAStatements.S_oeis_a289174

open OMA.S_oeis_a289174

theorem OMA.solution : type_of% @OMA.S_oeis_a289174.main := by
  intro n
  change (word n).count false + (word n).count true = (word n).length
  induction word n with
  | nil => rfl
  | cons b t ih => cases b <;> simp <;> omega
