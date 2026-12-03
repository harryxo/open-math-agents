import OMAStatements.S_arxiv_2609_31843
import Mathlib

open OMA.S_arxiv_2609_31843

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps v
  induction steps generalizing σ with
  | nil => simp [evolve]
  | cons p ps ih =>
    rw [evolve, ih]
    obtain ⟨x, i⟩ := p
    have hRight : x = v - 1 ↔ v = x + 1 := by omega
    have hLeft : x = v + 1 ↔ v = x - 1 := by omega
    have hHere : x = v ↔ v = x := eq_comm
    cases i <;>
      simp [applyInstruction, List.count_cons, beq_iff_eq, hRight, hLeft, hHere] <;>
      split_ifs <;> omega
