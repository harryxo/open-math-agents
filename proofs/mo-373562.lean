import OMAStatements.S_mo_373562
import Mathlib

open scoped BigOperators
open Finset Filter MeasureTheory Asymptotics
open OMA.S_mo_373562

theorem OMA.solution : type_of% @OMA.S_mo_373562.main := by
  intro δ hδ
  have hNonneg (n : ℕ) : 0 ≤ coefficient n :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n))
  have hCoeff (n : ℕ) (hn : 1 ≤ n) : coefficient n ≤ (n : ℝ)⁻¹ := by
    rcases hn.eq_or_lt with h | h
    · subst n
      simp [coefficient]
    · have hLog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h)
      rw [coefficient, mul_comm, ← div_div, ← one_div]
      exact div_le_div_of_nonneg_right
        ((div_le_one₀ hLog).mpr ArithmeticFunction.vonMangoldt_le_log) (Nat.cast_nonneg n)
  have hBound (n : ℕ) : (∑ k ∈ Icc 1 n, coefficient k) ≤ 1 + Real.log n := by
    calc
      _ ≤ ∑ k ∈ Icc 1 n, (k : ℝ)⁻¹ :=
        sum_le_sum fun k hk => hCoeff k (mem_Icc.mp hk).1
      _ = (harmonic n : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      _ ≤ _ := harmonic_le_one_add_log n
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrs : r < (δ : ℂ).re := by
    change δ / 2 < δ
    linarith
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, coefficient k) =O[atTop] fun n => (n : ℝ) ^ r := by
    refine IsBigO.of_bound (1 + r⁻¹) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hSumNonneg : 0 ≤ ∑ k ∈ Icc 1 n, coefficient k :=
      sum_nonneg fun k _ => hNonneg k
    have hPow : 1 ≤ (n : ℝ) ^ r := Real.one_le_rpow (by exact_mod_cast hn) hr.le
    have hLog := Real.log_le_rpow_div (Nat.cast_nonneg n) hr
    simp only [Real.norm_eq_abs, abs_of_nonneg hSumNonneg,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)]
    calc
      _ ≤ 1 + Real.log n := hBound n
      _ ≤ _ := by
        rw [add_mul, one_mul, mul_comm (r⁻¹)]
        exact add_le_add hPow (by simpa only [div_eq_mul_inv] using hLog)
  have hIntegral := LSeries_eq_mul_integral_of_nonneg coefficient hr.le hrs hO hNonneg
  have hSeries : LSeries (fun n => (coefficient n : ℂ)) (δ : ℂ) =
      Complex.ofReal (∑' n : ℕ, ArithmeticFunction.vonMangoldt n /
        ((n : ℝ) ^ (1 + δ) * Real.log n)) := by
    have hZero : (fun n => (coefficient n : ℂ)) 0 = 0 := by simp [coefficient]
    rw [LSeries_def₀ hZero, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
      ← Complex.ofReal_div]
    congr 1
    by_cases hn : n = 0
    · subst n
      simp [coefficient]
    · have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [coefficient, div_div, Real.rpow_add hn', Real.rpow_one]
      congr 1
      ring
  constructor
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← hSeries, hIntegral]
    congr 1
    calc
      _ = ∫ x in Set.Ioi (1 : ℝ),
          Complex.ofReal ((∑ n ∈ Icc 1 ⌊x⌋₊, coefficient n) * x ^ (-(δ + 1))) :=
        integral_complex_ofReal.symm
      _ = _ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx' : 0 ≤ x := (zero_lt_one.trans hx).le
        simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_cpow hx',
          Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one]
  · exact (log_riemannZeta_eq (by linarith : 1 < 1 + δ)).symm
