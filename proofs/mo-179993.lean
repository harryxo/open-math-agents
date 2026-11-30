import OMAStatements.S_mo_179993
import Mathlib

open Polynomial OMA.S_mo_179993

namespace OMA.P_mo_179993

theorem coeff0 (n : ℕ) (f : Fin (n + 1) → ℤ) (a b c d : ℤ) :
    (transformed n f a b c d).coeff 0 = form n f a c := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [transformed, form, Polynomial.eval_finset_sum]

theorem dvd_form (n : ℕ) (hn : 1 ≤ n) (f : Fin (n + 1) → ℤ) (x y g : ℤ) (hx : g ∣ x)
    (hy : g ∣ y) : g ∣ form n f x y := by
  unfold form
  apply Finset.dvd_sum
  intro i _
  have hi' := i.isLt
  by_cases hi : i.val < n
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow hx (by omega)) _) _
  · exact Dvd.dvd.mul_left (dvd_pow hy (by omega)) _

end OMA.P_mo_179993

open OMA.P_mo_179993 in
theorem OMA.solution : type_of% @OMA.S_mo_179993.main := by
  intro n f
  constructor
  · rintro ⟨x, y, hxy⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      refine ⟨1, 0, 0, 1, by norm_num, ?_⟩
      rw [coeff0]
      have e : form 0 f x y = form 0 f 1 0 := by simp [form]
      rw [← e]
      exact hxy
    · have hg : Int.gcd x y = 1 := by
        have h1 : ((Int.gcd x y : ℕ) : ℤ) ∣ form n f x y :=
          dvd_form n hn f x y _ (Int.gcd_dvd_left x y) (Int.gcd_dvd_right x y)
        rw [hxy] at h1
        have h2 := Int.eq_one_of_dvd_one (by positivity) h1
        exact_mod_cast h2
      refine ⟨x, -(Int.gcdB x y), y, Int.gcdA x y, ?_, ?_⟩
      · have h3 := Int.gcd_eq_gcd_ab x y
        rw [hg] at h3
        push_cast at h3
        linarith
      · rw [coeff0]
        exact hxy
  · rintro ⟨a, b, c, d, -, h⟩
    rw [coeff0] at h
    exact ⟨a, c, h⟩
