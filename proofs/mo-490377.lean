import OMAStatements.S_mo_490377
import Mathlib

open scoped BigOperators
open Finset Polynomial OMA.S_mo_490377

namespace OMA.P_mo_490377

private def stirling (first : Bool) (n k : ℕ) : ℕ :=
  if first then Nat.stirlingFirst n k else Nat.stirlingSecond n k

private def expCoeff (x : ℚ) (k : ℕ) : ℚ :=
  x ^ k / k.factorial

private lemma binomial (x y : ℚ) (i : ℕ) :
    (∑ k ∈ range (i + 1), expCoeff x k * expCoeff y (i - k)) =
      expCoeff (x + y) i := by
  unfold expCoeff
  rw [add_pow, sum_div]
  apply sum_congr rfl
  intro k hk
  have hki : k ≤ i := Nat.le_of_lt_succ (mem_range.mp hk)
  have hcast := congrArg (fun v : ℕ => (v : ℚ))
    (Nat.choose_mul_factorial_mul_factorial hki)
  push_cast at hcast
  have hchoose : (i.choose k : ℚ) =
      (i.factorial : ℚ) / ((k.factorial : ℚ) * (i - k).factorial) := by
    apply (eq_div_iff (by positivity)).2
    linear_combination hcast
  rw [hchoose]
  have hk' : (k.factorial : ℚ) ≠ 0 := by positivity
  have hdiff : ((i - k).factorial : ℚ) ≠ 0 := by positivity
  have hi' : (i.factorial : ℚ) ≠ 0 := by positivity
  field_simp

private def diagonal (first : Bool) (n k : ℕ) : ℚ :=
  (stirling first (n + k) k : ℚ) / (n + k).factorial

private def previous (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => f k

private def convolution (f : ℕ → ℚ) (i : ℕ) : ℚ :=
  ∑ k ∈ range (i + 1), expCoeff (-1) k * f (i - k)

private lemma kernel_succ (k : ℕ) :
    expCoeff (-1) (k + 1) * (k + 1 : ℕ) = -expCoeff (-1) k := by
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  simp only [expCoeff, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp

private lemma convolve_previous (f : ℕ → ℚ) (i : ℕ) :
    convolution (previous f) i = previous (convolution f) i := by
  cases i with
  | zero => simp [convolution, previous, expCoeff]
  | succ i =>
    unfold convolution
    rw [sum_range_succ]
    simp only [Nat.sub_self, previous, mul_zero, add_zero]
    apply sum_congr rfl
    intro k hk
    have he : i + 1 - k = (i - k) + 1 := by
      have := mem_range.mp hk
      omega
    rw [he]

private lemma convolve_index (f : ℕ → ℚ) (i : ℕ) :
    (∑ k ∈ range (i + 1), expCoeff (-1) k * (k : ℚ) * f (i - k)) =
      -previous (convolution f) i := by
  cases i with
  | zero => simp [previous]
  | succ i =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, previous, convolution, ← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    rw [kernel_succ, neg_mul, Nat.succ_sub_succ_eq_sub]

-- Convolution with the coefficients of exp(-t) cancels the previous diagonal term.
private lemma convolve_step (f g : ℕ → ℚ) (a b : ℚ)
    (step : ∀ i : ℕ, (a + i) * f i = previous f i + (b + i) * g i) (i : ℕ) :
    (a + i) * convolution f i = (b + i) * convolution g i +
      previous (convolution g) i := by
  calc
    _ = convolution (previous f) i +
        (∑ k ∈ range (i + 1), expCoeff (-1) k * (k : ℚ) * f (i - k)) +
        ((b + i) * convolution g i -
          ∑ k ∈ range (i + 1), expCoeff (-1) k * (k : ℚ) * g (i - k)) := by
      unfold convolution
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      have hsplit : (i : ℚ) = ((i - k : ℕ) : ℚ) + (k : ℚ) := by
        exact_mod_cast (Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hk))).symm
      rw [hsplit]
      linear_combination expCoeff (-1) k * step (i - k)
    _ = _ := by rw [convolve_previous, convolve_index, convolve_index]; ring

private def extra (first : Bool) (n : ℕ) : ℚ := if first then n else 0

private lemma diagonal_step (first : Bool) (n i : ℕ) :
    ((n : ℚ) + 1 + i) * diagonal first (n + 1) i =
      previous (diagonal first (n + 1)) i + (extra first n + i) * diagonal first n i := by
  cases i with
  | zero =>
    cases first <;> cases n <;> simp [diagonal, stirling, previous, extra]
  | succ i =>
    have h₁ : n + 1 + (i + 1) = (n + (i + 1)) + 1 := by omega
    have h₂ : n + 1 + i = n + (i + 1) := by omega
    have hd : ((n + (i + 1)).factorial : ℚ) ≠ 0 := by positivity
    have hn : (n : ℚ) + (i : ℚ) + 1 + 1 ≠ 0 := by positivity
    cases first <;>
      simp only [diagonal, stirling, Bool.false_eq_true, if_false, if_true, previous,
        extra, h₁, h₂, Nat.stirlingFirst_succ_succ, Nat.stirlingSecond_succ_succ,
        Nat.factorial_succ (n + (i + 1)), Nat.cast_add, Nat.cast_one, Nat.cast_mul,
        zero_add] <;>
      field_simp <;> ring

private def associated (first : Bool) (n i : ℕ) : ℚ :=
  (n + i).factorial * convolution (diagonal first n) i

private lemma associated_step (first : Bool) (n i : ℕ) :
    associated first (n + 1) (i + 1) =
      (extra first n + (i + 1 : ℕ)) * associated first n (i + 1) +
        ((n : ℚ) + 1 + i) * associated first n i := by
  have h := convolve_step (diagonal first (n + 1)) (diagonal first n) ((n : ℚ) + 1)
    (extra first n) (diagonal_step first n) (i + 1)
  have h₁ : n + 1 + (i + 1) = (n + (i + 1)) + 1 := by omega
  have hs : (n + (i + 1)).factorial = (n + i + 1) * (n + i).factorial :=
    Nat.factorial_succ (n + i)
  unfold associated
  rw [h₁, Nat.factorial_succ (n + (i + 1)), hs]
  simp only [previous, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h ⊢
  linear_combination ((n : ℚ) + i + 1) * (↑(n + i).factorial : ℚ) * h

private lemma associated_succ_zero (first : Bool) (n : ℕ) :
    associated first (n + 1) 0 = 0 := by
  cases first <;> simp [associated, convolution, diagonal, stirling, expCoeff]

private lemma associated_zero (first : Bool) (i : ℕ) :
    associated first 0 i = if i = 0 then 1 else 0 := by
  have h (k : ℕ) : diagonal first 0 k = expCoeff 1 k := by
    cases first <;> simp [diagonal, stirling, expCoeff, Nat.stirlingFirst_self,
      Nat.stirlingSecond_self]
  simp only [associated, convolution, h, binomial, neg_add_cancel, Nat.zero_add]
  cases i <;> simp [expCoeff]

private lemma associated_support (first : Bool) (n i : ℕ) (hi : n < i) :
    associated first n i = 0 := by
  induction n generalizing i with
  | zero => simp [associated_zero, Nat.ne_of_gt hi]
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [associated_step, ih (k + 1) (by omega), ih k (by omega)]
    ring

private noncomputable def row (f : ℕ → ℚ) (n : ℕ) : ℚ[X] :=
  ∑ k ∈ range (n + 1), C (f k) * X ^ k

private lemma eval_row (f : ℕ → ℚ) (n : ℕ) (x : ℚ) :
    (row f n).eval x = ∑ k ∈ range (n + 1), f k * x ^ k := by
  simp [row, eval_finsetSum]

private lemma coeff_row (f : ℕ → ℚ) (n : ℕ)
    (hf : ∀ k, n < k → f k = 0) (k : ℕ) : (row f n).coeff k = f k := by
  by_cases hk : k ∈ range (n + 1)
  · rw [row, finsetSum_coeff, sum_eq_single_of_mem k hk]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [hf k (by simpa using hk), row, finsetSum_coeff]
    apply sum_eq_zero
    intro j hj
    have hne : j ≠ k := fun he => hk (he ▸ hj)
    simp [Ne.symm hne]

private noncomputable def rowOperator (u v : ℚ) (p : ℚ[X]) : ℚ[X] :=
  (C u + C v * X) * p + X * (1 + X) * p.derivative

private lemma row_step (a b : ℕ → ℚ) (n : ℕ) (u v : ℚ)
    (ha : ∀ k, n < k → a k = 0) (hb : ∀ k, n + 1 < k → b k = 0)
    (h0 : b 0 = u * a 0)
    (hstep : ∀ k : ℕ, b (k + 1) = (u + (k + 1 : ℕ)) * a (k + 1) + (v + k) * a k) :
    row b (n + 1) = rowOperator u v (row a n) := by
  let p := row a n
  change row b (n + 1) = rowOperator u v p
  have hop : rowOperator u v p =
      C u * p + X * p.derivative + X * (C v * p + X * p.derivative) := by
    unfold rowOperator
    ring
  have hder (k : ℕ) : (X * p.derivative).coeff k = (k : ℚ) * p.coeff k := by
    cases k with
    | zero => simp
    | succ k => simp [coeff_X_mul, coeff_derivative, mul_comm]
  have hp (k : ℕ) : p.coeff k = a k := coeff_row a n ha k
  ext k
  rw [coeff_row b (n + 1) hb, hop]
  cases k with
  | zero => simpa [hp, coeff_X_mul_zero] using h0
  | succ k =>
    simp only [coeff_add, coeff_C_mul, hder, coeff_X_mul, hp]
    rw [hstep]
    ring

private def target (first : Bool) (n k : ℕ) : ℚ :=
  if first then T₂ n k else T₁ n k

private def targetWeight (first : Bool) (n : ℕ) : ℚ := if first then 1 else (n : ℚ) + 1

private lemma target_zero (first : Bool) (k : ℕ) :
    target first 0 k = if k = 0 then 1 else 0 := by
  cases first <;> cases k <;> simp [target, T₁, T₂]

private lemma target_succ_zero (first : Bool) (n : ℕ) :
    target first (n + 1) 0 = targetWeight first n * target first n 0 := by
  cases first <;> simp [target, targetWeight, T₁, T₂, Nat.cast_add, Nat.cast_mul]

private lemma target_step (first : Bool) (n k : ℕ) :
    target first (n + 1) (k + 1) =
      (targetWeight first n + (k + 1 : ℕ)) * target first n (k + 1) +
        ((n : ℚ) + 1 + k) * target first n k := by
  cases first <;> simp [target, targetWeight, T₁, T₂, Nat.cast_add, Nat.cast_mul] <;>
    ring_nf <;> simp

private lemma target_support (first : Bool) (n i : ℕ) (hi : n < i) :
    target first n i = 0 := by
  induction n generalizing i with
  | zero => simp [target_zero, Nat.ne_of_gt hi]
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [target_step, ih (k + 1) (by omega), ih k (by omega)]
    ring

private noncomputable def changeVariable (n : ℕ) (p : ℚ[X]) : ℚ[X] :=
  C ((-1 : ℚ) ^ n) * p.comp (-X - 1)

-- Reflecting the variable about -1/2 interchanges the relevant row operators.
private lemma change_step (n : ℕ) (u v : ℚ) (p : ℚ[X]) :
    changeVariable (n + 1) (rowOperator u v p) =
      rowOperator (v - u) v (changeVariable n p) := by
  unfold changeVariable rowOperator
  rw [derivative_C_mul]
  simp [derivative_comp, pow_succ] <;> ring

private lemma change_rows (first : Bool) (n : ℕ) :
    changeVariable n (row (associated first n) n) = row (target first n) n := by
  induction n with
  | zero => simp [changeVariable, row, associated_zero, target_zero]
  | succ n ih =>
    have hassoc := row_step (associated first n) (associated first (n + 1)) n
      (extra first n) ((n : ℚ) + 1) (associated_support first n)
      (associated_support first (n + 1)) (by
        rw [associated_succ_zero]
        cases n with
        | zero => cases first <;> simp [extra]
        | succ n => rw [associated_succ_zero, mul_zero])
      (associated_step first n)
    have htarget := row_step (target first n) (target first (n + 1)) n
      (targetWeight first n) ((n : ℚ) + 1) (target_support first n)
      (target_support first (n + 1)) (target_succ_zero first n) (target_step first n)
    rw [hassoc, change_step, ih, htarget]
    congr 1
    cases first <;> simp [extra, targetWeight]

private lemma triangle_sum (i : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ j ∈ range (i + 1), ∑ k ∈ range (j + 1), f (j - k) k) =
      ∑ m ∈ range (i + 1), ∑ k ∈ range (i + 1 - m), f m k := by
  rw [← sum_range_diag_flip]
  apply sum_congr rfl
  intro j _
  rw [← sum_range_reflect (fun k => f k (j - k)) (j + 1)]
  apply sum_congr rfl
  intro k hk
  have hkj := mem_range.mp hk
  have h₁ : j + 1 - 1 - k = j - k := by omega
  have h₂ : j - (j - k) = k := by omega
  rw [h₁, h₂]

private lemma evaluate_closed (first : Bool) (n : ℕ) (x : ℚ) :
    closedForm (stirling first) n x = (changeVariable n (row (associated first n) n)).eval x := by
  rw [changeVariable, eval_mul, eval_C, eval_comp, eval_row, mul_sum]
  simp only [eval_sub, eval_neg, eval_X, eval_one]
  unfold closedForm
  apply sum_congr rfl
  intro i _
  let f (m k : ℕ) : ℚ := (n + i).factorial * (-1 : ℚ) ^ n *
    diagonal first n m * (-(x + 1)) ^ m * expCoeff x k * expCoeff 1 (i - (m + k))
  calc
    _ = ∑ j ∈ range (i + 1), ∑ k ∈ range (j + 1), f (j - k) k := by
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k hk
      have hkj := mem_range.mp hk
      have harith : n + j - k = n + (j - k) := by omega
      have hindex : (j - k) + k = j := by omega
      have hsign : (-1 : ℚ) ^ (n + j + k) = (-1) ^ n * (-1) ^ (j - k) := by
        have he : n + j + k = n + (j - k) + 2 * k := by omega
        rw [he, pow_add, pow_add, pow_mul]
        norm_num
      have hpow : (-(x + 1)) ^ (j - k) = (-1) ^ (j - k) * (x + 1) ^ (j - k) := by
        rw [← mul_pow, neg_one_mul]
      simp only [f, diagonal, expCoeff, harith, hindex, hsign, hpow, one_pow,
        div_eq_mul_inv, mul_inv_rev]
      ring
    _ = ∑ m ∈ range (i + 1), ∑ k ∈ range (i + 1 - m), f m k := triangle_sum i f
    _ = ∑ m ∈ range (i + 1), (n + i).factorial * (-1 : ℚ) ^ n *
        diagonal first n m * (-(x + 1)) ^ m * expCoeff (x + 1) (i - m) := by
      apply sum_congr rfl
      intro m hm
      have hmi := mem_range.mp hm
      rw [show i + 1 - m = i - m + 1 by omega, ← binomial x 1, mul_sum]
      apply sum_congr rfl
      intro k _
      unfold f
      rw [show i - (m + k) = i - m - k by omega]
      ring
    _ = _ := by
      rw [← sum_range_reflect (fun m => (n + i).factorial * (-1 : ℚ) ^ n *
        diagonal first n m * (-(x + 1)) ^ m * expCoeff (x + 1) (i - m)) (i + 1)]
      simp only [associated, convolution, mul_sum, sum_mul]
      apply sum_congr rfl
      intro m hm
      have hmi : m ≤ i := Nat.le_of_lt_succ (mem_range.mp hm)
      have h₁ : i + 1 - 1 - m = i - m := by omega
      have h₂ : i - (i - m) = m := by omega
      have hpow : (-(x + 1)) ^ (i - m) * (x + 1) ^ m =
          (-(x + 1)) ^ i * (-1) ^ m := by
        calc
          _ = (-(x + 1)) ^ (i - m) * ((-(x + 1)) ^ m * (-1) ^ m) := by
            rw [← mul_pow, show (-(x + 1)) * (-1 : ℚ) = x + 1 by ring]
          _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hmi]
      rw [h₁, h₂, show -x - 1 = -(x + 1) by ring]
      simp only [expCoeff, div_eq_mul_inv]
      linear_combination ((n + i).factorial : ℚ) * (-1 : ℚ) ^ n *
        diagonal first n (i - m) * (m.factorial : ℚ)⁻¹ * hpow

private lemma prove_identity (first : Bool) (n : ℕ) (x : ℚ) :
    closedForm (stirling first) n x = ∑ k ∈ range (n + 1), target first n k * x ^ k := by
  rw [evaluate_closed, change_rows, eval_row]

end OMA.P_mo_490377

theorem OMA.solution : type_of% @OMA.S_mo_490377.main := by
  intro n x
  exact ⟨OMA.P_mo_490377.prove_identity false n x, OMA.P_mo_490377.prove_identity true n x⟩
