import OMAStatements.S_mo_156684
import Mathlib

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace OMA.P_mo_156684

private theorem row_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (x : Ω → Fin n → ℂ) (b : Fin n → ℂ)
    (hInt : ∀ j k, Integrable (fun ω => x ω j * conj (x ω k)) μ)
    (hMoment : ∀ j k,
      (∫ ω, x ω j * conj (x ω k) ∂μ) = if j = k then 1 else 0) :
    (∫ ω, ‖∑ j, b j * x ω j‖ ^ 2 ∂μ) = ∑ j, ‖b j‖ ^ 2 := by
  let z (ω : Ω) : ℂ := ∑ j, b j * x ω j
  let term (j k : Fin n) (ω : Ω) : ℂ :=
    (b j * conj (b k)) * (x ω j * conj (x ω k))
  have hTerm (j k : Fin n) : Integrable (term j k) μ :=
    (hInt j k).const_mul (b j * conj (b k))
  have hRow (j : Fin n) : Integrable (fun ω => ∑ k, term j k ω) μ :=
    integrable_finsetSum _ (fun k _ => hTerm j k)
  have hSum : Integrable (fun ω => ∑ j, ∑ k, term j k ω) μ :=
    integrable_finsetSum _ (fun j _ => hRow j)
  have expand (ω : Ω) : z ω * conj (z ω) = ∑ j, ∑ k, term j k ω := by
    unfold z
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul]
    exact mul_mul_mul_comm _ _ _ _
  have diagonal (j : Fin n) :
      (∑ k, ∫ ω, term j k ω ∂μ) = b j * conj (b j) := by
    simp only [term, integral_const_mul, hMoment, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  have integral_sum :
      (∫ ω, ∑ j, ∑ k, term j k ω ∂μ) = ∑ j, b j * conj (b j) := by
    rw [integral_finsetSum _ (fun j _ => hRow j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum _ (fun k _ => hTerm j k), diagonal]
  have norm_as_re (ω : Ω) :
      ‖z ω‖ ^ 2 = (∑ j, ∑ k, term j k ω).re := by
    rw [← expand, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change (∫ ω, ‖z ω‖ ^ 2 ∂μ) = _
  simp_rw [norm_as_re]
  change (∫ ω, Complex.reCLM (∑ j, ∑ k, term j k ω) ∂μ) = _
  rw [Complex.reCLM.integral_comp_comm hSum, integral_sum]
  simp only [Complex.mul_conj, map_sum, Complex.reCLM_apply, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

end OMA.P_mo_156684

theorem OMA.solution : type_of% @OMA.S_mo_156684.main := by
  intro Ω _ μ _ n x G _ _ hInt hMoment i
  exact OMA.P_mo_156684.row_error μ x ((1 - G) i) hInt hMoment
