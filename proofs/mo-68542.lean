import OMAStatements.S_mo_68542
import Mathlib

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

namespace OMA.P_mo_68542

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem frobenius_as_sqrt (U : Matrix ι κ ℂ) :
    ‖U‖ = Real.sqrt (∑ i, ∑ j, ‖U i j‖ ^ 2) := by
  simp only [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Real.rpow_two]

private theorem trace_product_bound (U : Matrix ι κ ℂ) (V : Matrix κ ι ℂ) :
    ‖trace (U * V)‖ ≤ ‖U‖ * ‖V‖ := by
  have hsum : ‖trace (U * V)‖ ≤ ∑ i, ∑ j, ‖U i j‖ * ‖V j i‖ := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι × κ))
    (fun p ↦ ‖U p.1 p.2‖) (fun p ↦ ‖V p.2 p.1‖)
  simp only [← Finset.univ_product_univ, Finset.sum_product] at hcs
  have hswap : (∑ i : ι, ∑ j : κ, ‖V j i‖ ^ 2) = ∑ j : κ, ∑ i : ι, ‖V j i‖ ^ 2 :=
    Finset.sum_comm
  rw [hswap] at hcs
  rw [frobenius_as_sqrt, frobenius_as_sqrt]
  exact hsum.trans hcs

private theorem trace_self_re (X : Matrix ι κ ℂ) :
    (trace (X * Xᴴ)).re = ‖X‖ ^ 2 := by
  have hsum : 0 ≤ ∑ i, ∑ j, ‖X i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [frobenius_as_sqrt, Real.sq_sqrt hsum]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Complex.re_sum, conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

private theorem quad_bound (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (X : Matrix ι κ ℂ) :
    ‖trace (A * X * B * Xᴴ)‖ ≤ ‖A‖ * ‖B‖ * ‖X‖ ^ 2 := by
  have hAXB : ‖A * X * B‖ ≤ (‖A‖ * ‖X‖) * ‖B‖ :=
    (frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _) (norm_nonneg _))
  calc
    _ ≤ ‖A * X * B‖ * ‖Xᴴ‖ := trace_product_bound _ _
    _ ≤ ((‖A‖ * ‖X‖) * ‖B‖) * ‖X‖ := by
      rw [frobenius_norm_conjTranspose]
      exact mul_le_mul_of_nonneg_right hAXB (norm_nonneg _)
    _ = _ := by ring

end OMA.P_mo_68542

open OMA.P_mo_68542 in
theorem OMA.solution : type_of% @OMA.S_mo_68542.main := by
  intro m n A B C r X _ _ hbudget
  rw [trace_self_re] at hbudget
  have hX : ‖X‖ ≤ Real.sqrt r := Real.le_sqrt_of_sq_le hbudget
  have hq : ‖trace (A * X * B * Xᴴ)‖ ≤ ‖A‖ * ‖B‖ * r :=
    (quad_bound A B X).trans (mul_le_mul_of_nonneg_left hbudget (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hc : ‖trace (C * X)‖ ≤ ‖C‖ * Real.sqrt r :=
    (trace_product_bound C X).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _))
  have hc' : ‖trace (Cᴴ * Xᴴ)‖ ≤ ‖C‖ * Real.sqrt r := by
    refine (trace_product_bound _ _).trans ?_
    rw [frobenius_norm_conjTranspose, frobenius_norm_conjTranspose]
    exact mul_le_mul_of_nonneg_left hX (norm_nonneg _)
  calc
    _ ≤ ‖trace (A * X * B * Xᴴ) + trace (C * X) + trace (Cᴴ * Xᴴ)‖ := Complex.re_le_norm _
    _ ≤ ‖trace (A * X * B * Xᴴ)‖ + ‖trace (C * X)‖ + ‖trace (Cᴴ * Xᴴ)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith
