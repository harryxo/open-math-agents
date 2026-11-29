import OMAStatements.S_oeis_a089677
import Mathlib

namespace OMA.P_oeis_a089677

open OMA.S_oeis_a089677
open Polynomial Finset

private lemma constant_denominator :
    PowerSeries.constantCoeff (2 - PowerSeries.exp ℚ) = 1 := by
  rw [map_sub, PowerSeries.constantCoeff_exp, map_ofNat]
  norm_num

private lemma series_identity :
    (2 - PowerSeries.exp ℚ) * fubiniSeries = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constant_denominator]; exact one_ne_zero)

private lemma convolution (n : ℕ) :
    PowerSeries.coeff n (fubiniSeries * PowerSeries.exp ℚ) * n.factorial =
      ∑ k ∈ range (n + 1), (n.choose k : ℚ) * fubini k := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hchoose :
      (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have hne : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  rw [PowerSeries.coeff_exp, show algebraMap ℚ ℚ (1 / ((n - k).factorial : ℚ)) =
    1 / ((n - k).factorial : ℚ) by simp, fubini, ← hchoose]
  field_simp

private lemma fubini_equation (n : ℕ) :
    2 * fubini n - ∑ k ∈ range (n + 1), (n.choose k : ℚ) * fubini k =
      if n = 0 then 1 else 0 := by
  have h : 2 * fubiniSeries - fubiniSeries * PowerSeries.exp ℚ = 1 := by
    rw [← series_identity, sub_mul, mul_comm (PowerSeries.exp ℚ) fubiniSeries]
  have hc := congrArg (fun p : PowerSeries ℚ => PowerSeries.coeff n p * n.factorial) h
  change PowerSeries.coeff n (2 * fubiniSeries - fubiniSeries * PowerSeries.exp ℚ) *
    (n.factorial : ℚ) = PowerSeries.coeff n 1 * (n.factorial : ℚ) at hc
  rw [map_sub, sub_mul, convolution,
    show (2 : PowerSeries ℚ) = PowerSeries.C 2 by rw [map_ofNat],
    PowerSeries.coeff_C_mul, mul_assoc, ← fubini, PowerSeries.coeff_one] at hc
  rw [hc]
  split_ifs with hn
  · subst n
    norm_num
  · simp

private lemma fubini_zero : fubini 0 = 1 := by
  have h := fubini_equation 0
  norm_num at h
  linarith

private lemma fubini_ge_one (n : ℕ) : 1 ≤ fubini n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, fubini_zero]
    have hrec := fubini_equation n
    rw [if_neg hn, sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hrec
    have h0 : 0 ∈ range n := mem_range.mpr (Nat.pos_of_ne_zero hn)
    have hsum : (n.choose 0 : ℚ) * fubini 0 ≤
        ∑ k ∈ range n, (n.choose k : ℚ) * fubini k :=
      single_le_sum (f := fun k => (n.choose k : ℚ) * fubini k)
        (fun k hk => mul_nonneg (by positivity) ((by norm_num : (0 : ℚ) ≤ 1).trans
          (ih k (mem_range.mp hk)))) h0
    rw [Nat.choose_zero_right, Nat.cast_one, fubini_zero, one_mul] at hsum
    linarith

private lemma sequence_nonneg (n : ℕ) : 0 ≤ sequence n := by
  have h : (-1 : ℚ) ^ n ≤ 1 := by
    simpa [abs_pow] using le_abs_self ((-1 : ℚ) ^ n)
  exact div_nonneg (sub_nonneg.mpr (h.trans (fubini_ge_one n))) (by norm_num)

private noncomputable def moments (w : ℕ → ℚ) : Polynomial ℚ →ₗ[ℚ] ℚ :=
  (basisMonomials ℚ).constr ℚ w

private lemma moments_X_pow (w : ℕ → ℚ) (n : ℕ) :
    moments w (X ^ n) = w n := by
  simpa [moments, monomial_one_right_eq_X_pow] using
    (basisMonomials ℚ).constr_basis ℚ w n

private lemma moments_coeff_sum (w : ℕ → ℚ) (p : Polynomial ℚ) (k : ℕ)
    (hk : p.natDegree < k) :
    moments w p = ∑ j : Fin k, p.coeff j.val * w j.val := by
  rw [Fin.sum_univ_eq_sum_range (fun j => p.coeff j * w j)]
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hk]
  simp only [map_sum, ← smul_eq_C_mul, map_smul, moments_X_pow, smul_eq_mul]

private lemma moments_binomial (n : ℕ) :
    moments fubini ((1 + X) ^ n) = ∑ k ∈ range (n + 1), (n.choose k : ℚ) * fubini k := by
  have h : (1 + X : Polynomial ℚ) ^ n =
      ∑ k ∈ range (n + 1), (n.choose k : ℚ) • X ^ k := by
    rw [add_comm, add_pow]
    simp [smul_eq_C_mul, mul_comm]
  rw [h]
  simp [moments_X_pow]

private lemma fubini_shift (p : Polynomial ℚ) :
    2 * moments fubini p - moments fubini (p.comp (1 + X)) = p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.add_comp, eval_add]
    linarith
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    simp only [← smul_eq_C_mul, map_smul, moments_X_pow, moments_binomial, smul_eq_mul]
    rw [show 2 * (c * fubini n) = c * (2 * fubini n) by ring, ← mul_sub,
      fubini_equation, smul_eq_C_mul, eval_mul, eval_C, eval_pow, eval_X]
    cases n <;> simp

private lemma difference_shift (m : ℕ) :
    (difference m).comp (1 + X) - difference m =
      2 * (1 + X) ^ m - ((1 + X) ^ m).comp (1 + X) := by
  have h := congrArg (fun p : Polynomial ℚ => p.comp (1 + X))
    (bernoulli_comp_one_add_X (m + 1))
  simp only [Nat.add_sub_cancel, add_comp, smul_comp, pow_comp, X_comp] at h
  have hs :
      C ((m + 1 : ℚ)⁻¹) * ((m + 1) • (1 + X : Polynomial ℚ) ^ m) = (1 + X) ^ m := by
    rw [nsmul_eq_mul, ← mul_assoc]
    have he : C ((m + 1 : ℚ)⁻¹) * ((m + 1 : ℕ) : Polynomial ℚ) = 1 := by
      rw [← map_natCast C, ← map_mul, Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ (by positivity),
        map_one]
    rw [he, one_mul]
  simp only [difference, sub_comp, mul_comp, C_comp]
  rw [h, show (2 : Polynomial ℚ) * (1 + X) ^ m = (1 + X) ^ m + (1 + X) ^ m by ring]
  linear_combination hs

private lemma difference_at_zero (m : ℕ) : (difference m).eval 0 = -1 := by
  simp [difference, eval_comp]

private lemma difference_at_neg_one (m : ℕ) :
    (difference m).eval (-1) = -2 * (if m = 0 then 1 else 0) := by
  have hh := bernoulli_eval_one_add (m + 1) (0 : ℚ)
  simp only [add_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hh
  have hne : (m + 1 : ℚ) ≠ 0 := by positivity
  simp only [difference, eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_one,
    eval_X, add_neg_cancel, eval_pow, hh]
  have hz : (0 : ℚ) ^ m = if m = 0 then 1 else 0 := by cases m <;> simp
  rw [← hz]
  field_simp
  ring

private lemma fubini_difference (m : ℕ) : moments fubini (difference m) = 0 := by
  have h1 := fubini_shift (difference m)
  have h2 := fubini_shift ((1 + X : Polynomial ℚ) ^ m)
  have h3 := congrArg (moments fubini) (difference_shift m)
  simp only [map_sub, two_mul, map_add] at h3
  simp only [eval_pow, eval_add, eval_one, eval_X, add_zero, one_pow] at h2
  rw [difference_at_zero] at h1
  linarith

private lemma sequence_functional (p : Polynomial ℚ) :
    moments sequence p = (moments fubini p - p.eval (-1)) / 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eval_add, hp, hq]
    ring
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [← smul_eq_C_mul, map_smul, moments_X_pow, smul_eq_mul]
    rw [show c • (X : Polynomial ℚ) ^ n = C c * X ^ n by rw [smul_eq_C_mul]]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    unfold OMA.S_oeis_a089677.sequence
    ring

private lemma row_functional (i : ℕ) : moments sequence (row i) = if i = 1 then 1 else 0 := by
  cases i with
  | zero =>
    have h : moments fubini (1 : Polynomial ℚ) = 1 := by
      simpa [fubini_zero] using moments_X_pow fubini 0
    simp [row, sequence_functional, h]
  | succ m =>
    rw [row, sequence_functional, fubini_difference, difference_at_neg_one]
    cases m <;> norm_num

private lemma shift_monic : IsMonicOfDegree (1 + X : Polynomial ℚ) 1 := by
  simpa [add_comm] using isMonicOfDegree_X_add_one (1 : ℚ)

private lemma bernoulli_monic (n : ℕ) : IsMonicOfDegree (Polynomial.bernoulli n) n := by
  rw [isMonicOfDegree_iff]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr ?_, ?_⟩
  · intro j hj
    simp [coeff_bernoulli, not_le.mpr hj]
  · simp [coeff_bernoulli, _root_.bernoulli_zero]

private lemma shifted_bernoulli_monic (m : ℕ) :
    IsMonicOfDegree ((Polynomial.bernoulli (m + 1)).comp (1 + X)) (m + 1) := by
  simpa only [mul_one] using (bernoulli_monic (m + 1)).comp one_ne_zero shift_monic

private lemma tail_degree (m : ℕ) : ((1 + X : Polynomial ℚ) ^ m).natDegree = m := by
  rw [shift_monic.monic.natDegree_pow, shift_monic.natDegree_eq, mul_one]

private lemma difference_degree (m : ℕ) : (difference m).natDegree ≤ m + 1 := by
  unfold difference
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_sub_le _ _).trans
      (max_le (shifted_bernoulli_monic m).natDegree_eq.le (by simp))
  · simpa only [tail_degree] using Nat.le_succ m

private lemma difference_lead (m : ℕ) : (difference m).coeff (m + 1) = (m + 1 : ℚ)⁻¹ := by
  have hbez := (isMonicOfDegree_iff _ _).mp (shifted_bernoulli_monic m)
  have ht : ((1 + X : Polynomial ℚ) ^ m).coeff (m + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [tail_degree]; omega)
  simp [difference, coeff_C_mul, coeff_sub, hbez.2, ht]

private lemma row_degree (i : ℕ) : (row i).natDegree ≤ i := by
  cases i with
  | zero => simp [row]
  | succ m => exact difference_degree m

private lemma row_diagonal (i : ℕ) : (row i).coeff i ≠ 0 := by
  cases i with
  | zero => simp [row]
  | succ m => rw [row, difference_lead]; positivity

private lemma matrix_isUnit (N : ℕ) : IsUnit (coefficientMatrix N).det := by
  apply isUnit_iff_ne_zero.mpr
  rw [Matrix.det_of_isLowerTriangular]
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => row_diagonal i.val)
  · intro i j hij
    exact coeff_eq_zero_of_natDegree_lt ((row_degree i.val).trans_lt hij)

private lemma column_solution (N : ℕ) :
    (coefficientMatrix N).mulVec (fun j => sequence j.val) = fun i => if i = 1 then 1 else 0 := by
  funext i
  change (∑ j : Fin (N + 2), (row i.val).coeff j.val * sequence j.val) = _
  rw [← moments_coeff_sum sequence _ _ ((row_degree i.val).trans_lt i.isLt), row_functional]
  have h : i.val = 1 ↔ i = (1 : Fin (N + 2)) := by
    rw [Fin.ext_iff]
    change i.val = 1 ↔ i.val = 1 % (N + 2)
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [if_congr h rfl rfl]

private lemma inverse_column (N : ℕ) (i : Fin (N + 2)) :
    ((coefficientMatrix N)⁻¹) i 1 = sequence i.val := by
  let M := coefficientMatrix N
  let v : Fin (N + 2) → ℚ := fun j => sequence j.val
  have hs : M.mulVec v = fun k => if k = 1 then 1 else 0 := column_solution N
  have hi : M⁻¹.mulVec (M.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (matrix_isUnit N), Matrix.one_mulVec]
  rw [hs] at hi
  have h := congrFun hi i
  change (∑ j : Fin (N + 2), M⁻¹ i j * (if j = 1 then 1 else 0)) = sequence i.val at h
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h

end OMA.P_oeis_a089677

theorem OMA.solution : type_of% @OMA.S_oeis_a089677.main := by
  intro N i
  rw [OMA.P_oeis_a089677.inverse_column, abs_of_nonneg (OMA.P_oeis_a089677.sequence_nonneg _)]
