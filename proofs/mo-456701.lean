import OMAStatements.S_mo_456701
import Mathlib

namespace OMA.P_mo_456701

open OMA.S_mo_456701

theorem key : ∀ ℓ ∈ Finset.Icc 1 2, ∀ m ∈ Finset.range 13,
    B (ℓ + 2 * m + 2) ℓ = (ℓ + 2 * m) ^ 2 * B (ℓ + 2 * m) ℓ ∧ B (ℓ + 2 * m) ℓ ≠ 0 := by
  decide +kernel

end OMA.P_mo_456701

theorem OMA.solution : type_of% @OMA.S_mo_456701.main := by
  intro ℓ hℓ m hm
  obtain ⟨h1, h2⟩ := OMA.P_mo_456701.key ℓ hℓ m hm
  have h2' : (OMA.S_mo_456701.B (ℓ + 2 * m) ℓ : ℚ) ≠ 0 := by exact_mod_cast h2
  rw [h1]
  push_cast
  field_simp
