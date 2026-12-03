import OMAStatements.S_mo_237098
import Mathlib

open OMA.S_mo_237098 (ratio)

theorem OMA.solution : type_of% @OMA.S_mo_237098.main := by
  have hmono : StrictMono ratio := by
    intro m n h
    have hcast : (m : ℚ) < (n : ℚ) := by exact_mod_cast h
    let a : ℚ := (m : ℚ) + 3
    let b : ℚ := (n : ℚ) + 3
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have hab : a < b := by
      dsimp [a, b]
      linarith only [hcast]
    change (a ^ 2 - 1) / (2 * a) < (b ^ 2 - 1) / (2 * b)
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have hprod : 0 < (b - a) * (a * b + 1) :=
      mul_pos (sub_pos.mpr hab) (by positivity)
    nlinarith only [hprod]
  refine ⟨fun t => by ring, ?_, hmono, Set.infinite_range_of_injective hmono.injective⟩
  intro n
  let t : ℚ := (n : ℚ) + 3
  have ht : 3 ≤ t := by
    dsimp [t]
    linarith only [Nat.cast_nonneg (α := ℚ) n]
  change 1 < (t ^ 2 - 1) / (2 * t)
  have hden : 0 < 2 * t := by linarith only [ht]
  apply (lt_div_iff₀ hden).2
  nlinarith only [ht, sq_nonneg (t - 3)]
