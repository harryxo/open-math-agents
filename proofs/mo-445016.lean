import OMAStatements.S_mo_445016
import Mathlib

open OMA.S_mo_445016

namespace OMA.P_mo_445016

open Finset MvPolynomial
open scoped BigOperators

private noncomputable def otherSquares (i j : Fin 5) : R :=
  ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j), X k ^ 2

private noncomputable def pairTerm (i j : Fin 5) : R :=
  2 * (X i + X j) ^ 2 * otherSquares i j

private noncomputable def exponents (i j k : Fin 5) : Fin 5 →₀ ℕ :=
  Finsupp.single k 2 + Finsupp.single i 1 + Finsupp.single j 1

private noncomputable def m211 : R :=
  ∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j),
    ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j), monomial (exponents i j k) 1

private theorem pair_numerator (i j : Fin 5) :
    (X i + X j) * (euler i m22 - euler j m22) =
      pairTerm i j * (X i - X j) := by
  fin_cases i <;> fin_cases j <;>
    simp [m22, pairTerm, otherSquares, euler, Finset.sum_filter, Fin.sum_univ_five] <;>
    ring

private theorem pair_quotient (i j : Fin 5) (hij : i < j) :
    algebraMap R K ((X i + X j) * (euler i m22 - euler j m22)) /
      algebraMap R K (X i - X j) = algebraMap R K (pairTerm i j) := by
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hden : algebraMap R K (X i - X j) ≠ 0 := by
    rw [map_sub, sub_ne_zero]
    exact fun h => (ne_of_lt hij) (X_injective (hinj h))
  apply (div_eq_iff hden).2
  rw [← map_mul, pair_numerator]

private theorem diagonal :
    (∑ i : Fin 5, euler i (euler i m22)) = 8 * m22 := by
  have htwo (i : Fin 5) : pderiv i (2 : R) = 0 := by
    rw [← map_ofNat (C : ℚ →+* R) 2, pderiv_C]
  simp [m22, euler, Finset.sum_filter, Fin.sum_univ_five, Pi.single_apply, htwo]
  ring

private theorem interaction :
    C (1 / 2 : ℚ) *
        (∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j), pairTerm i j) =
      6 * m22 + 2 * m211 := by
  have hsum :
      (∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j), pairTerm i j) =
        12 * m22 + 4 * m211 := by
    simp [m22, m211, pairTerm, otherSquares, exponents, monomial_add_single,
      ← X_pow_eq_monomial, Finset.sum_filter, Fin.sum_univ_five]
    ring
  rw [hsum, ← map_ofNat (C : ℚ →+* R) 12, ← map_ofNat (C : ℚ →+* R) 4,
    mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  norm_num [map_ofNat]

private theorem m22_coeff : coeff exponent211 m22 = 0 := by
  simp [m22, Finset.sum_filter, Fin.sum_univ_five, X_pow_eq_monomial, monomial_mul,
    coeff_monomial, exponent211, Finsupp.ext_iff, Finsupp.single_apply, Fin.forall_fin_succ]

private theorem m211_coeff : coeff exponent211 m211 = 1 := by
  simp [m211, Finset.sum_filter, Fin.sum_univ_five, coeff_monomial, exponents, exponent211,
    Finsupp.ext_iff, Finsupp.single_apply, Fin.forall_fin_succ]

theorem certifiedCoefficient (α : ℚ) :
    ∃ p : R, hamiltonian α m22 = algebraMap R K p ∧ p.coeff exponent211 = 2 := by
  let p : R := C (α / 2) * (8 * m22) + (6 * m22 + 2 * m211)
  refine ⟨p, ?_, ?_⟩
  · unfold hamiltonian
    rw [diagonal]
    have hsum :
        (∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j),
          algebraMap R K ((X i + X j) * (euler i m22 - euler j m22)) /
            algebraMap R K (X i - X j)) =
          algebraMap R K
            (∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j), pairTerm i j) := by
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j hj
      exact pair_quotient i j (Finset.mem_filter.mp hj).2
    rw [hsum, ← map_mul, interaction, ← map_add]
  · change coeff exponent211 (C (α / 2) * (8 * m22) + (6 * m22 + 2 * m211)) = 2
    rw [← map_ofNat (C : ℚ →+* R) 8, ← map_ofNat (C : ℚ →+* R) 6,
      ← map_ofNat (C : ℚ →+* R) 2]
    simp [coeff_add, coeff_C_mul, m22_coeff, m211_coeff]

end OMA.P_mo_445016

theorem OMA.solution : type_of% @OMA.S_mo_445016.main := by
  exact OMA.P_mo_445016.certifiedCoefficient
