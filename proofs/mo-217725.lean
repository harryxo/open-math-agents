import OMAStatements.S_mo_217725
import Mathlib

open Polynomial OMA.S_mo_217725

namespace OMA.P_mo_217725

private theorem eulerian_at_zero (r : ℕ) : (eulerian r).eval 0 = 1 := by
  induction r with
  | zero => simp [eulerian]
  | succ r ih => simp [eulerian, ih]

private theorem eulerian_at_one (r : ℕ) : (eulerian r).eval 1 = (r.factorial : ℂ) := by
  induction r with
  | zero => simp [eulerian]
  | succ r ih =>
    simp [eulerian, ih, Nat.factorial_succ, add_comm]

private theorem coeff_first_mul (p q : Polynomial ℂ) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) =
    ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) by decide]
  simp

private theorem coeff_first_prod {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℂ)
    (hzero : ∀ i ∈ s, (p i).coeff 0 = 1) :
    (∏ i ∈ s, p i).coeff 1 = ∑ i ∈ s, (p i).coeff 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert i s hi ih =>
    have hs (j : ι) (hj : j ∈ s) := hzero j (Finset.mem_insert_of_mem hj)
    have hprod : (∏ j ∈ s, p j).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero, eval_prod]
      exact Finset.prod_eq_one fun j hj => (coeff_zero_eq_eval_zero (p j)).symm ▸ hs j hj
    rw [Finset.prod_insert hi, Finset.sum_insert hi, coeff_first_mul,
      hzero i (Finset.mem_insert_self i s), hprod, one_mul, mul_one, ih hs, add_comm]

private theorem coeff_first_pow (n : ℕ) :
    (((1 - X : Polynomial ℂ) ^ n).coeff 1) = -(n : ℂ) := by
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ, coeff_first_mul, ih]
    simp [coeff_zero_eq_eval_zero, Polynomial.coeff_one] <;> ring

private theorem coeff_first_pair (z : ℂ) :
    (((1 - C z * X) * (1 - C (z⁻¹) * X) : Polynomial ℂ).coeff 1) = -(z + z⁻¹) := by
  rw [coeff_first_mul]
  simp [coeff_sub, coeff_zero_eq_eval_zero, Polynomial.coeff_one] <;> ring

end OMA.P_mo_217725

open OMA.P_mo_217725

theorem OMA.solution : type_of% @OMA.S_mo_217725.main := by
  intro n x ζ hz hfac
  let P := eulerian (2 * n + 1)
  let pair (j : Fin (n + 1)) : Polynomial ℂ :=
    (1 - C (ζ j) * X) * (1 - C ((ζ j)⁻¹) * X)
  change (1 - X) ^ (2 * n + 2) - C (x ^ 2) * X * P = ∏ j, pair j at hfac
  have hfactorial : ((2 * n + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine ⟨?_, ?_, ?_⟩
  · have hprod := coeff_first_prod Finset.univ pair (by
      intro j _
      simp [pair, coeff_zero_eq_eval_zero])
    have hleft : (C (x ^ 2) * X * P).coeff 1 = x ^ 2 := by
      rw [mul_assoc, coeff_C_mul, show 1 = 0 + 1 by rfl, coeff_X_mul,
        coeff_zero_eq_eval_zero, show P.eval 0 = 1 from eulerian_at_zero _, mul_one]
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff 1) hfac
    change ((1 - X) ^ (2 * n + 2) - C (x ^ 2) * X * P : Polynomial ℂ).coeff 1 =
      (∏ j, pair j).coeff 1 at hc
    rw [coeff_sub, coeff_first_pow, hleft, hprod] at hc
    simp only [pair, coeff_first_pair, Finset.sum_neg_distrib, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat] at hc
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [nsmul_eq_mul]
    push_cast
    linear_combination -hc
  · have hc := congrArg (fun p : Polynomial ℂ => p.eval 1) hfac
    change ((1 - X) ^ (2 * n + 2) - C (x ^ 2) * X * P : Polynomial ℂ).eval 1 =
      (∏ j, pair j).eval 1 at hc
    have hP : P.eval 1 = ((2 * n + 1).factorial : ℂ) := eulerian_at_one _
    simp only [eval_sub, eval_pow, eval_one, eval_X, sub_self,
      zero_pow (show 2 * n + 2 ≠ 0 by omega), eval_mul, eval_C, mul_one, zero_sub,
      hP, eval_prod] at hc
    have hval (j : Fin (n + 1)) : (pair j).eval 1 = -1 * (ζ j + (ζ j)⁻¹ - 2) := by
      simp only [pair, eval_mul, eval_sub, eval_one, eval_X, eval_C, mul_one]
      linear_combination (mul_inv_cancel₀ (hz j))
    simp_rw [hval] at hc
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ] at hc
    apply (eq_div_iff hfactorial).mpr
    linear_combination -hc
  · intro j
    have hzero : (∏ i, pair i).eval (ζ j) = 0 := by
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [pair, hz j]
    have hc := congrArg (fun p : Polynomial ℂ => p.eval (ζ j)) hfac
    change ((1 - X) ^ (2 * n + 2) - C (x ^ 2) * X * P : Polynomial ℂ).eval (ζ j) =
      (∏ i, pair i).eval (ζ j) at hc
    rw [hzero] at hc
    have heq : (1 - ζ j) ^ (2 * n + 2) = x ^ 2 * (ζ j * P.eval (ζ j)) := by
      simpa only [eval_sub, eval_pow, eval_one, eval_X, eval_mul, eval_C, sub_eq_zero, mul_assoc]
        using hc
    have hden : ζ j * P.eval (ζ j) ≠ 0 := by
      intro hd
      have hpow : (1 - ζ j) ^ (2 * n + 2) = 0 := by simpa [hd] using heq
      have hz1 : ζ j = 1 := by
        apply Eq.symm
        apply sub_eq_zero.mp
        by_contra h
        exact pow_ne_zero _ h hpow
      rw [hz1, one_mul, show P.eval 1 = ((2 * n + 1).factorial : ℂ) from eulerian_at_one _] at hd
      exact hfactorial hd
    exact ⟨hden, (eq_div_iff hden).mpr heq.symm⟩
