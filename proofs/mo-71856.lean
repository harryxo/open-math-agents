import OMAStatements.S_mo_71856
import Mathlib

open Real

namespace OMA.P_mo_71856

theorem bern6 : bernoulli 6 = 1 / 42 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_def]
  have h5 : bernoulli' 5 = 0 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose]
  norm_num [Finset.sum_range_succ, Nat.choose, h5]

theorem zeta6 : riemannZeta 6 = (π : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  rw [show (2 : ℂ) * ((3 : ℕ) : ℂ) = 6 by norm_num] at h
  rw [h, bern6]
  norm_num [Nat.factorial]
  ring

theorem alg (x : ℂ) (h0 : x ≠ 0) (h1 : x - 1 ≠ 0) (h2 : x ^ 2 - 1 ≠ 0) (h3 : x ^ 3 - 1 ≠ 0)
    (h6 : x ^ 6 - 1 ≠ 0) :
    (1 - (x ^ 2)⁻¹)⁻¹ * (1 - (x ^ 3)⁻¹)⁻¹ / (1 - (x ^ 6)⁻¹)⁻¹ = 1 - 1 / (x - x ^ 2) := by
  have e1 : x - x ^ 2 ≠ 0 := by
    have : x - x ^ 2 = -(x * (x - 1)) := by ring
    rw [this]; exact neg_ne_zero.mpr (mul_ne_zero h0 h1)
  have h1' : 1 - x ≠ 0 := by
    intro h; apply h1; linear_combination -h
  have a2 : 1 - (x ^ 2)⁻¹ = (x ^ 2 - 1) / x ^ 2 := by field_simp
  have a3 : 1 - (x ^ 3)⁻¹ = (x ^ 3 - 1) / x ^ 3 := by field_simp
  have a6 : 1 - (x ^ 6)⁻¹ = (x ^ 6 - 1) / x ^ 6 := by field_simp
  rw [a2, a3, a6, inv_div, inv_div, inv_div]
  field_simp
  ring

theorem cpow_term (p : Nat.Primes) (n : ℕ) :
    (p : ℂ) ^ (-(n : ℂ)) = ((p : ℂ) ^ n)⁻¹ := by
  rw [Complex.cpow_neg, Complex.cpow_natCast]

theorem pointwise (p : Nat.Primes) :
    (1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2)) =
      (1 - ((p : ℂ) ^ 2)⁻¹)⁻¹ * (1 - ((p : ℂ) ^ 3)⁻¹)⁻¹ / (1 - ((p : ℂ) ^ 6)⁻¹)⁻¹ := by
  have hp : 2 ≤ (p : ℕ) := p.2.two_le
  symm
  apply alg
  · exact_mod_cast p.2.ne_zero
  · intro h
    have : (p : ℂ) = 1 := by linear_combination h
    have : (p : ℕ) = 1 := by exact_mod_cast this
    omega
  · intro h
    have : ((p : ℕ) : ℂ) ^ 2 = ((1 : ℕ) : ℂ) := by push_cast; linear_combination h
    have : (p : ℕ) ^ 2 = 1 := by exact_mod_cast this
    have : 1 < (p : ℕ) ^ 2 := Nat.one_lt_pow (by norm_num) (by omega)
    omega
  · intro h
    have : ((p : ℕ) : ℂ) ^ 3 = ((1 : ℕ) : ℂ) := by push_cast; linear_combination h
    have : (p : ℕ) ^ 3 = 1 := by exact_mod_cast this
    have : 1 < (p : ℕ) ^ 3 := Nat.one_lt_pow (by norm_num) (by omega)
    omega
  · intro h
    have : ((p : ℕ) : ℂ) ^ 6 = ((1 : ℕ) : ℂ) := by push_cast; linear_combination h
    have : (p : ℕ) ^ 6 = 1 := by exact_mod_cast this
    have : 1 < (p : ℕ) ^ 6 := Nat.one_lt_pow (by norm_num) (by omega)
    omega

theorem main_tprod :
    ∏' p : Nat.Primes, (1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2)) =
      riemannZeta 2 * riemannZeta 3 / riemannZeta 6 := by
  have h2 := riemannZeta_eulerProduct_hasProd (s := ((2 : ℕ) : ℂ)) (by norm_num)
  have h3 := riemannZeta_eulerProduct_hasProd (s := ((3 : ℕ) : ℂ)) (by norm_num)
  have h6 := riemannZeta_eulerProduct_hasProd (s := ((6 : ℕ) : ℂ)) (by norm_num)
  have hz : riemannZeta ((6 : ℕ) : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have H := (h2.mul h3).div₀ h6 hz
  simp only [cpow_term] at H
  have hfun : (fun p : Nat.Primes => (1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2))) =
      (fun p : Nat.Primes => (1 - ((p : ℂ) ^ 2)⁻¹)⁻¹ * (1 - ((p : ℂ) ^ 3)⁻¹)⁻¹ /
        (1 - ((p : ℂ) ^ 6)⁻¹)⁻¹) := by
    funext p
    exact pointwise p
  rw [hfun, H.tprod_eq]
  norm_num

end OMA.P_mo_71856

theorem OMA.solution : type_of% @OMA.S_mo_71856.main := by
  rw [OMA.P_mo_71856.main_tprod, riemannZeta_two, OMA.P_mo_71856.zeta6]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring
