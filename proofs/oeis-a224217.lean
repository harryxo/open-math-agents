import OMAStatements.S_oeis_a224217
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a224217.main := by
  intro b hp
  have htwo : ¬ 2 ∣ b ^ 2 + 4 * b + 9 := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have hthree : ¬ 3 ∣ b ^ 2 + 4 * b + 9 := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  rw [Nat.dvd_iff_mod_eq_zero] at htwo hthree
  have hb := (Nat.mod_modEq b 6).symm
  have hpoly := ((hb.pow 2).add (hb.mul_left 4)).add_right 9
  change (b ^ 2 + 4 * b + 9) % 6 =
    ((b % 6) ^ 2 + 4 * (b % 6) + 9) % 6 at hpoly
  have hlt : b % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases h : b % 6 <;> norm_num [h] at hpoly ⊢ <;> omega
