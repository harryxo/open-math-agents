import OMAStatements.S_mo_219194
import Mathlib

/-- Count the displayed example directly. In fact, any five-row matrix with
seven weight-two columns and three weight-three columns must repeat a pair
of occupied rows. The columns use sixteen row pairs counted with multiplicity
and there are only ten available. -/
theorem OMA.solution : type_of% @OMA.S_mo_219194.main := by
  decide
