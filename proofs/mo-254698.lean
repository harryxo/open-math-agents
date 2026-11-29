import OMAStatements.S_mo_254698
import Mathlib

open OMA.S_mo_254698

theorem OMA.solution : type_of% @OMA.S_mo_254698.main := by
  constructor
  · intro p hp
    change p.1 * p.2.1 - p.2.2 ^ 2 + 1 = 0 at hp
    constructor
    · change p.2.1 * p.1 - (-p.2.2) ^ 2 + 1 = 0
      linear_combination hp
    · change p.2.1 * (p.1 + p.2.1 + 2 * p.2.2) - (-p.2.1 - p.2.2) ^ 2 + 1 = 0
      linear_combination hp
  · rintro ⟨x, y, z⟩
    simp [g1]
