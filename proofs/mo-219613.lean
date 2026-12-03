import OMAStatements.S_mo_219613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219613.main := by
  intro G _ _ hcard H hindex
  rcases (Subgroup.normal_of_index_eq_two hindex).eq_bot_or_eq_top with hbot | htop
  · rw [hbot, Subgroup.index_bot] at hindex
    exact hcard hindex
  · rw [htop, Subgroup.index_top] at hindex
    omega
