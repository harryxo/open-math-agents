import OMAStatements.S_mo_160467
import Mathlib

namespace OMA.P_mo_160467

theorem key (A B C E : ℂ) :
    A * E - B * C = 0 ↔
      ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ * A + c₂ * B = 0 ∧ c₁ * C + c₂ * E = 0 := by
  constructor
  · intro h
    by_cases hab : A = 0 ∧ B = 0
    · obtain ⟨ha, hb⟩ := hab
      by_cases hce : C = 0 ∧ E = 0
      · obtain ⟨hc, he⟩ := hce
        refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
        · rw [ha, hb]; ring
        · rw [hc, he]; ring
      · refine ⟨E, -C, ?_, ?_, ?_⟩
        · by_contra hne
          push_neg at hne
          exact hce ⟨neg_eq_zero.mp hne.2, hne.1⟩
        · rw [ha, hb]; ring
        · ring
    · refine ⟨B, -A, ?_, ?_, ?_⟩
      · by_contra hne
        push_neg at hne
        exact hab ⟨neg_eq_zero.mp hne.2, hne.1⟩
      · ring
      · linear_combination (-1 : ℂ) * h
  · rintro ⟨c₁, c₂, hne, h1, h2⟩
    have k1 : c₁ * (A * E - B * C) = 0 := by
      linear_combination E * h1 - B * h2
    have k2 : c₂ * (A * E - B * C) = 0 := by
      linear_combination A * h2 - C * h1
    rcases hne with h | h
    · exact (mul_eq_zero.mp k1).resolve_left h
    · exact (mul_eq_zero.mp k2).resolve_left h

end OMA.P_mo_160467

theorem OMA.solution : type_of% @OMA.S_mo_160467.main := by
  intro α β i j _ _ _ _ _
  have hid : α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i =
      (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1) := by ring
  refine ⟨hid, ?_⟩
  rw [hid, OMA.P_mo_160467.key]
  constructor
  · rintro ⟨c₁, c₂, hne, h1, h2⟩
    exact ⟨c₁, c₂, hne, by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨c₁, c₂, hne, h1, h2⟩
    exact ⟨c₁, c₂, hne, by linear_combination h1, by linear_combination h2⟩
