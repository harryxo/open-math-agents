import OMAStatements.S_mo_444926
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_444926.main := by
  intro alpha ha m n p q h
  have hnq : n = q := by
    by_contra hne
    have hsq : (n : ℝ)^2 ≠ (q : ℝ)^2 := by
      intro heq
      have hcast := (sq_eq_sq₀ (Nat.cast_nonneg n) (Nat.cast_nonneg q)).mp heq
      exact hne (by exact_mod_cast hcast)
    have hd : (n : ℤ)^2 - (q : ℤ)^2 ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr hsq
    have hirr := ha.mul_intCast hd
    have heq : alpha * (↑((n : ℤ)^2 - (q : ℤ)^2) : ℝ) = ↑((p : ℤ)^2 - (m : ℤ)^2) := by
      push_cast
      linarith only [h]
    exact (hirr.ne_int _) heq
  subst q
  have hsq : (m : ℝ)^2 = (p : ℝ)^2 := add_right_cancel h
  have hcast := (sq_eq_sq₀ (Nat.cast_nonneg m) (Nat.cast_nonneg p)).mp hsq
  exact ⟨by exact_mod_cast hcast, rfl⟩
