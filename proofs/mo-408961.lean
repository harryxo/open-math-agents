import OMAStatements.S_mo_408961
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_408961.main := by
  intro x c a δ A _ _ ha _ _ _ hBound
  apply hBound.trans
  apply Finset.sum_le_sum
  intro n _
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (le_max_left _ _) ha.le
