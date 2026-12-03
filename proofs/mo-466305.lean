import OMAStatements.S_mo_466305
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466305.main := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂
  constructor
  · intro h
    have h₀ := h 0
    have hpos := h 1
    have hneg := h (-1)
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (1 / 2 : ℂ) * hpos + (1 / 2 : ℂ) * hneg - h₀
    · linear_combination (1 / 2 : ℂ) * hneg - (1 / 2 : ℂ) * hpos
    · linear_combination h₀
  · rintro ⟨hlead, hmiddle, hconstant⟩ t
    linear_combination t ^ 2 * hlead - t * hmiddle + hconstant
