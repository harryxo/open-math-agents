import OMAStatements.S_mo_251068
import Mathlib

namespace OMA.P_mo_251068

open OMA.S_mo_251068
open scoped BigOperators

private theorem product_monomials {ι : Type*} (s : Finset ι)
    (exponent : ι → Fin 2 →₀ ℕ) (coefficient : ι → Polynomial ℚ) :
    (∏ i ∈ s, MvPolynomial.monomial (exponent i) (coefficient i)) =
      MvPolynomial.monomial (∑ i ∈ s, exponent i) (∏ i ∈ s, coefficient i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, MvPolynomial.monomial_mul,
      Finset.sum_insert hi, Finset.prod_insert hi]

private theorem exponents_match {n d : ℕ} (multiplicity : Fin (d + 1) → Fin (n + 1)) :
    (∑ j : Fin (d + 1), degree (multiplicity j) ((j : ℕ) * multiplicity j)) = degree n d ↔
      (∑ j : Fin (d + 1), (multiplicity j : ℕ)) = n ∧
        (∑ j : Fin (d + 1), (j : ℕ) * (multiplicity j : ℕ)) = d := by
  constructor
  · intro h
    have hT := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    have hX := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    exact ⟨by simpa [degree, Finsupp.finsetSum_apply] using hT,
      by simpa [degree, Finsupp.finsetSum_apply] using hX⟩
  · rintro ⟨hT, hX⟩
    ext i
    fin_cases i
    · simpa [degree, Finsupp.finsetSum_apply] using hT
    · simpa [degree, Finsupp.finsetSum_apply] using hX

end OMA.P_mo_251068

open OMA.S_mo_251068 OMA.P_mo_251068
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_251068.main := by
  intro n d
  simp only [factor, Fintype.prod_sum, MvPolynomial.coeff_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro multiplicity _
  simp only [product_monomials, MvPolynomial.coeff_monomial, exponents_match]
