import OMAStatements.S_mo_480800
import Mathlib

namespace OMA.P_mo_480800

open Finset Polynomial OMA.S_mo_480800

private theorem echo_expand (n : ℕ) :
    echoLaw n = ∏ k : Fin n, (C ((k.val : ℚ) / n) +
      C (((n : ℚ) - k.val) / n) * X * echoLaw k.val) := by
  unfold echoLaw
  rw [Nat.strongRecOn_eq]

private theorem positive_expand (n : ℕ) :
    positiveLaw n = ∏ k : Fin n, (C (((k.val : ℚ) + 1) / (n + 1)) +
      C (((n : ℚ) - k.val) / (n + 1)) * X * positiveLaw k.val) := by
  unfold positiveLaw
  rw [Nat.strongRecOn_eq]

private theorem echo_zero : echoLaw 0 = 1 := by
  rw [echo_expand 0]
  exact Finset.prod_of_isEmpty _

private theorem comp_prod {ι : Type} [Fintype ι]
    (f : ι → Polynomial ℚ) (q : Polynomial ℚ) :
    (∏ k, f k).comp q = ∏ k, (f k).comp q :=
  map_prod (compRingHom q) f univ

private theorem law_eq (n : ℕ) : echoLaw n = answerLaw n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [echo_zero, answerLaw]
    | succ n =>
      rw [echo_expand, Fin.prod_univ_succ, answerLaw, positive_expand]
      simp only [Fin.val_zero, Nat.cast_zero, zero_div, map_zero, sub_zero]
      rw [div_self (by positivity : (↑(n + 1) : ℚ) ≠ 0), map_one, one_mul]
      rw [echo_zero, mul_one, zero_add, comp_prod]
      congr 1
      apply prod_congr rfl
      intro k _
      rw [ih k.succ.val k.succ.isLt]
      simp [answerLaw, pow_two, mul_assoc, Nat.cast_succ, Fin.val_succ]

private theorem eval_one (n : ℕ) : (echoLaw n).eval 1 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [echo_expand, eval_prod]
    apply prod_eq_one
    intro k _
    simp only [eval_add, eval_C, eval_mul, eval_X, mul_one, ih k.val k.isLt]
    rw [← add_div]
    ring_nf
    exact div_self (by exact_mod_cast (Nat.zero_lt_of_lt k.isLt).ne')

private noncomputable def mean (n : ℕ) : ℚ :=
  (derivative (echoLaw n)).eval 1

private theorem mean_expand (n : ℕ) :
    mean n = ∑ k : Fin n, (((n : ℚ) - k.val) / n) * (1 + mean k.val) := by
  have hone (k : Fin n) :
      (C ((k.val : ℚ) / n) +
        C (((n : ℚ) - k.val) / n) * X * echoLaw k.val).eval 1 = 1 := by
    simp only [eval_add, eval_C, eval_mul, eval_X, mul_one, eval_one]
    rw [← add_div]
    have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt).ne'
    rw [show (k.val : ℚ) + ((n : ℚ) - k.val) = n by ring, div_self hn]
  unfold mean
  rw [echo_expand n, derivative_prod_finset, eval_finsetSum]
  apply sum_congr rfl
  intro k _
  simp only [eval_mul, eval_prod, hone, prod_const_one, one_mul,
    derivative_add, derivative_C, zero_add, derivative_mul, derivative_X,
    zero_mul, zero_add, mul_one, eval_add, eval_C, eval_X, eval_one]
  ring

private def chooseSum (n r : ℕ) : ℚ :=
  ∑ j ∈ range (n + 1), (n.choose (j + r) : ℚ) / (j + 1).factorial

private theorem chooseSum_succ (n r : ℕ) :
    chooseSum (n + 1) (r + 1) = chooseSum n (r + 1) + chooseSum n r := by
  unfold chooseSum
  rw [sum_range_succ]
  rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 1 + (r + 1))]
  simp only [Nat.cast_zero, zero_div, add_zero, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [show j + (r + 1) = (j+r) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add, add_div]
  ring

private theorem chooseSum_one (n : ℕ) :
    chooseSum n 1 = ∑ j ∈ range n, chooseSum j 0 := by
  induction n with
  | zero => norm_num [chooseSum]
  | succ n ih =>
    rw [chooseSum_succ n 0, ih, sum_range_succ]

private theorem chooseSum_two (n : ℕ) :
    chooseSum (n + 1) 2 = ∑ j ∈ range n, ((n : ℚ) - j) * chooseSum j 0 := by
  induction n with
  | zero => norm_num [chooseSum, sum_range_succ, Nat.choose]
  | succ n ih =>
    rw [chooseSum_succ (n + 1) 1, ih, chooseSum_one, sum_range_succ, sum_range_succ]
    push_cast
    rw [← add_assoc, ← sum_add_distrib]
    have hs : (∑ j ∈ range n, (((n : ℚ) - j) * chooseSum j 0 + chooseSum j 0)) =
        ∑ j ∈ range n, ((n : ℚ) + 1 - j) * chooseSum j 0 := by
      apply sum_congr rfl
      intro j _
      ring
    rw [hs]
    ring

private theorem scaled_chooseSum (n : ℕ) :
    ((n : ℚ) + 1) * (chooseSum n 0 - 1) = chooseSum (n + 1) 2 := by
  unfold chooseSum
  rw [sum_range_succ']
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one]
  have h0 : (1 : ℚ) / ↑(0 + 1 : ℕ).factorial = 1 := by norm_num
  rw [h0, add_sub_cancel_right]
  rw [mul_sum, sum_range_succ, sum_range_succ,
    Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 2),
    Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 1 + 2)]
  simp only [Nat.cast_zero, zero_div, add_zero]
  apply sum_congr rfl
  intro j _
  rw [Nat.factorial_succ (j + 1), Nat.cast_mul]
  rw [mul_div_assoc']
  have h := congrArg (fun a : ℕ => (a : ℚ)) (Nat.add_one_mul_choose_eq n (j + 1))
  push_cast at h
  rw [h]
  simp only [Nat.cast_add, Nat.cast_one]
  have hj : (j : ℚ) + 1 + 1 ≠ 0 := by positivity
  field_simp

private theorem mean_eq (n : ℕ) : mean n = meanAnswer n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [mean_expand 0, meanAnswer, Finset.sum_of_isEmpty]
    | succ n =>
      rw [mean_expand, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Nat.cast_succ]
      rw [div_self (by positivity : (n : ℚ) + 1 ≠ 0), ih 0 (by omega), meanAnswer,
        add_zero, one_mul]
      have hsum :
          (∑ i : Fin n, (((n : ℚ) + 1 - i.succ.val) / ((n : ℚ) + 1)) *
            (1 + mean i.succ.val)) =
          (2 / ((n : ℚ) + 1)) *
            ∑ j ∈ range n, ((n : ℚ) - j) * chooseSum j 0 := by
        rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
        apply sum_congr rfl
        intro i _
        rw [ih i.succ.val i.succ.isLt]
        simp only [Fin.val_succ, Nat.cast_succ]
        change (((n : ℚ) + 1 - ((i.val : ℚ) + 1)) / ((n : ℚ) + 1)) *
            (1 + (2 * chooseSum i.val 0 - 1)) =
          (2 / ((n : ℚ) + 1)) * (((n : ℚ) - i.val) * chooseSum i.val 0)
        ring
      rw [hsum, ← chooseSum_two, ← scaled_chooseSum]
      change 1 + 2 / ((n : ℚ) + 1) * (((n : ℚ) + 1) * (chooseSum n 0 - 1)) =
        2 * chooseSum n 0 - 1
      field_simp
      ring

private theorem coeff_nonneg_mul {P Q : Polynomial ℚ}
    (hP : ∀ j, 0 ≤ P.coeff j) (hQ : ∀ j, 0 ≤ Q.coeff j) :
    ∀ j, 0 ≤ (P * Q).coeff j := by
  intro j
  rw [coeff_mul]
  exact sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)

private theorem coeff_nonneg_prod {ι : Type} (s : Finset ι) (P : ι → Polynomial ℚ)
    (hP : ∀ i ∈ s, ∀ j, 0 ≤ (P i).coeff j) : ∀ j, 0 ≤ (∏ i ∈ s, P i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    simp only [prod_empty, coeff_one]
    split <;> norm_num
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact coeff_nonneg_mul (hP i (mem_insert_self i s))
      (ih (fun k hk => hP k (mem_insert_of_mem hk)))

private theorem law_nonneg (n j : ℕ) : 0 ≤ (echoLaw n).coeff j := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    rw [echo_expand]
    apply coeff_nonneg_prod
    intro k _ m
    rw [coeff_add]
    refine add_nonneg ?_ (coeff_nonneg_mul (coeff_nonneg_mul ?_ ?_) (ih k.val k.isLt) m)
    · rw [coeff_C]
      split <;> positivity
    · intro i
      rw [coeff_C]
      have hkn : (k.val : ℚ) ≤ n := by exact_mod_cast k.isLt.le
      split <;> positivity
    · intro i
      rw [coeff_X]
      split <;> norm_num

private theorem median_spec (n : ℕ) :
    let m := medianAnswer (echoLaw n)
    1 / 2 ≤ cumulative (echoLaw n) m ∧ ∀ j < m, cumulative (echoLaw n) j < 1 / 2 := by
  let P := echoLaw n
  have hmono : Monotone (cumulative P) := by
    intro a b hab
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hab))
      (fun i _ _ => law_nonneg n i)
  have htop : cumulative P P.natDegree = 1 := by
    simpa [cumulative, eval_eq_sum_range] using eval_one n
  have hhalf : 1 / 2 ≤ cumulative P P.natDegree := by rw [htop]; norm_num
  have hex : ∃ j, 1 / 2 ≤ cumulative P j := ⟨P.natDegree, hhalf⟩
  have hfind : Nat.find hex ≤ P.natDegree := Nat.find_min' hex hhalf
  have hmedian : medianAnswer P = Nat.find hex := by
    unfold medianAnswer
    have hfilter : (range (P.natDegree + 1)).filter (fun j => cumulative P j < 1 / 2) =
        range (Nat.find hex) := by
      ext j
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨_, hj⟩
        by_contra! hle
        exact (not_lt_of_ge ((Nat.find_spec hex).trans (hmono hle))) hj
      · intro hj
        exact ⟨by omega, lt_of_not_ge (Nat.find_min hex hj)⟩
    rw [hfilter, card_range]
  change 1 / 2 ≤ cumulative P (medianAnswer P) ∧
    ∀ j < medianAnswer P, cumulative P j < 1 / 2
  rw [hmedian]
  exact ⟨Nat.find_spec hex, fun j hj => lt_of_not_ge (Nat.find_min hex hj)⟩

private theorem mode_spec (n m : ℕ) :
    m ∈ modeAnswers (echoLaw n) ↔ ∀ j : ℕ, (echoLaw n).coeff j ≤ (echoLaw n).coeff m := by
  rw [modeAnswers, mem_filter]
  constructor
  · rintro ⟨hm, hmax⟩ j
    by_cases hj : j ∈ (echoLaw n).support
    · exact hmax j hj
    · rw [notMem_support_iff.mp hj]
      exact law_nonneg n m
  · intro hmax
    have hne : echoLaw n ≠ 0 := by
      intro h
      simpa [h] using eval_one n
    obtain ⟨j, hj⟩ := support_nonempty.mpr hne
    have hpos := lt_of_le_of_ne (law_nonneg n j) (mem_support_iff.mp hj).symm
    exact ⟨mem_support_iff.mpr (ne_of_gt (hpos.trans_le (hmax j))),
      fun j _ => hmax j⟩

end OMA.P_mo_480800

open OMA.P_mo_480800

theorem OMA.solution : type_of% @OMA.S_mo_480800.main := by
  intro n
  refine ⟨law_eq n, mean_eq n, ?_, ?_⟩
  · rw [← law_eq n]
    exact median_spec n
  · rw [← law_eq n]
    exact mode_spec n
