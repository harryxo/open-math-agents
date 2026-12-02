import OMAStatements.S_mo_253149
import Mathlib

open LaurentPolynomial

namespace OMA.P_mo_253149

set_option maxHeartbeats 800000 in
private theorem unit_is_monomial (u : (LaurentPolynomial ℂ)ˣ) :
    ∃ j : ℤ, ∃ a : ℂ, a ≠ 0 ∧ (u : LaurentPolynomial ℂ) = C a * T j := by
  obtain ⟨m, P, hP⟩ := exists_T_pow (u : LaurentPolynomial ℂ)
  obtain ⟨n, Q, hQ⟩ := exists_T_pow (↑(u⁻¹) : LaurentPolynomial ℂ)
  have hPQ : P * Q = (Polynomial.X : Polynomial ℂ) ^ (m + n) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hP, hQ, Polynomial.toLaurent_X_pow, Int.natCast_add, T_add,
      mul_mul_mul_comm, Units.mul_inv, one_mul]
  have hdiv : P ∣ (Polynomial.X : Polynomial ℂ) ^ (m + n) := ⟨Q, hPQ.symm⟩
  obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow Polynomial.prime_X (m + n)).mp hdiv
  obtain ⟨v, hv⟩ := hassoc.symm
  obtain ⟨a, ha, haC⟩ := Polynomial.isUnit_iff.mp v.isUnit
  have hmonomial : P = Polynomial.C a * Polynomial.X ^ k := by
    rw [mul_comm (Polynomial.C a), haC]
    exact hv.symm
  refine ⟨(k : ℤ) - (m : ℤ), a, ha.ne_zero, ?_⟩
  calc
    (u : LaurentPolynomial ℂ) = (↑u * T (m : ℤ)) * T (-(m : ℤ)) := by
      rw [mul_T_assoc, add_neg_cancel, T_zero, mul_one]
    _ = Polynomial.toLaurent P * T (-(m : ℤ)) := by rw [hP]
    _ = _ := by
      rw [hmonomial, Polynomial.toLaurent_C_mul_X_pow, mul_T_assoc, sub_eq_add_neg]

end OMA.P_mo_253149

open OMA.P_mo_253149

theorem OMA.solution : type_of% @OMA.S_mo_253149.main := by
  constructor
  · refine ⟨T 1, isUnit_T 1, ?_⟩
    intro c h
    have hcoeff := congrArg (fun f : LaurentPolynomial ℂ => f.coeff 1) h
    norm_num [T_apply, C_apply] at hcoeff
  · rintro f ⟨u, rfl⟩ ⟨c, hc, hinv⟩
    obtain ⟨j, a, ha, hu⟩ := unit_is_monomial u
    have hcompare : C a * T (-j) = C (c * a) * T j := by
      calc
        C a * T (-j) = invert (↑u : LaurentPolynomial ℂ) := by
          rw [hu, map_mul, invert_C, invert_T]
        _ = C c * ↑u := hinv
        _ = _ := by rw [hu, ← mul_assoc, ← map_mul]
    have hj : j = 0 := by
      by_contra hj
      have hne : -j ≠ j := by omega
      rw [← single_eq_C_mul_T a (-j), ← single_eq_C_mul_T (c * a) j] at hcompare
      have hcoeff := congrArg (fun g : LaurentPolynomial ℂ => g.coeff j) hcompare
      have hzero : (0 : ℂ) = c * a := by
        simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hne,
          if_neg hne.symm, if_true, if_pos rfl] using hcoeff
      exact (mul_ne_zero hc ha) hzero.symm
    exact ⟨a, ha, by simpa only [hj, T_zero, mul_one] using hu⟩
