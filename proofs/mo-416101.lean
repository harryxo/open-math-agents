import OMAStatements.S_mo_416101
import Mathlib

open OMA.S_mo_416101 in
theorem OMA.solution : type_of% @OMA.S_mo_416101.main := by
  intro S V L I T ℓ β ρ₁ ρ₂ μ δ ρ α γ hD hRates hLatent hActive
  unfold uCoefficient
  dsimp only
  rw [div_mul_cancel₀ _ hRates]
  field_simp [hD]
  unfold weightDenominator
  linear_combination (μ + δ) * hActive + δ * hLatent
