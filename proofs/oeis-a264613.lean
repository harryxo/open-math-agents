import OMAStatements.S_oeis_a264613
import Mathlib

/-!
We interpret the binary bits of the index as successive descents and ascents.
Counting by final rank represents each polynomial at positive integer arguments
and supplies a bound for its signed value at minus one. The equality cases
give two families of roots. Ordering them gives the three interleaved sequences
and the coefficient recurrence of the stated generating function.
-/

namespace OMA.P_oeis_a264613
open OMA.S_oeis_a264613
open Finset

private lemma mem_bits {k t : ℕ} : t ∈ bits k ↔ 0 < t ∧ k.testBit (t - 1) = true := by
  unfold bits
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, ht, hb⟩
    exact ⟨by omega, hb⟩
  · rintro ⟨ht, hb⟩
    have hle := Nat.ge_two_pow_of_testBit hb
    have hp : t - 1 < 2 ^ (t - 1) := Nat.lt_two_pow_self
    exact ⟨by omega, by omega, hb⟩

private lemma bits_top {k n : ℕ} (hk : k < 2 ^ n) :
    bits (2 ^ n + k) = insert (n + 1) (bits k) := by
  ext t
  simp only [mem_bits, mem_insert]
  by_cases ht : t = n + 1
  · subst t
    simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hk]
  · have hne : t - 1 ≠ n ∨ t = 0 := by omega
    rcases hne with hne | rfl
    · rcases lt_or_gt_of_ne hne with hlo | hhi
      · simp [ht, Nat.testBit_two_pow_add_gt hlo]
      · have hbound : 2 ^ n + k < 2 ^ (t - 1) :=
          (show 2 ^ n + k < 2 ^ (n + 1) by rw [pow_succ]; omega).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hbound, Nat.testBit_lt_two_pow (by omega : k < 2 ^ (t - 1))]
        simp [ht]
    · simp

private lemma bit_sub_lt {k t : ℕ} (ht : t ∈ bits k) : k - 2 ^ (t - 1) < k := by
  have h := Nat.ge_two_pow_of_testBit (mem_bits.mp ht).2
  have hpos : 0 < 2 ^ (t - 1) := by positivity
  omega

private lemma Q_stable (k : ℕ) :
    ∀ fuel ≥ k + 1, ∀ x, Q fuel k x = P k x := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro fuel hf x
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold P
      rw [Q, Q]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have hl := bit_sub_lt ht
      rw [ih _ hl fuel (by omega), ih _ hl k (by omega)]

private lemma P_step (k : ℕ) (x : ℚ) :
    P k x = (-1) ^ (bits k).card +
      ∑ t ∈ bits k, P (k - 2 ^ (t - 1)) (t : ℚ) * binom x t := by
  unfold P
  rw [Q]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Q_stable (k - 2 ^ (t - 1)) k (by have := bit_sub_lt ht; omega)]
  rfl

private lemma P_zero (x : ℚ) : P 0 x = 1 := by
  have hb : bits 0 = ∅ := by ext t; simp [mem_bits]
  rw [P_step, hb]
  simp

/-- Adding the highest bit appends a binomial term and changes the signs of the earlier terms. -/
private lemma P_top (k : ℕ) :
    ∀ n, k < 2 ^ n → ∀ x, P (2 ^ n + k) x = P k (n + 1 : ℕ) * binom x (n + 1) - P k x := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hk x
    have hn : n + 1 ∉ bits k := by simp [mem_bits, Nat.testBit_lt_two_pow hk]
    conv_lhs => rw [P_step, bits_top hk, card_insert_of_notMem hn, sum_insert hn, pow_succ]
    have htop : 2 ^ n + k - 2 ^ (n + 1 - 1) = k := by simp
    rw [htop]
    have sum_flip :
        (∑ t ∈ bits k, P (2 ^ n + k - 2 ^ (t - 1)) (t : ℚ) * binom x t) =
          -(∑ t ∈ bits k, P (k - 2 ^ (t - 1)) (t : ℚ) * binom x t) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun t ht => ?_
      have ht_le : 2 ^ (t - 1) ≤ k := Nat.ge_two_pow_of_testBit (mem_bits.mp ht).2
      have htn : t < n + 1 := by
        by_contra! h
        exact (not_le_of_gt hk) ((Nat.pow_le_pow_right (by decide) (by omega : n ≤ t - 1)).trans ht_le)
      have key : binom (t : ℚ) (n + 1) = 0 := by
        unfold binom
        rw [descPochhammer_eval_coe_nat_of_lt htn, zero_div]
      have hc : 2 ^ n + k - 2 ^ (t - 1) = 2 ^ n + (k - 2 ^ (t - 1)) := by omega
      have hl := bit_sub_lt ht
      rw [hc, ih _ hl n (by omega), key]
      ring
    rw [sum_flip]
    rw [P_step k x]
    ring

private lemma binom_nat (x t : ℕ) : binom (x : ℚ) t = (x.choose t : ℚ) := by
  unfold binom
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp [Nat.factorial_ne_zero]

private lemma binom_neg_one (t : ℕ) : binom (-1) t = (-1) ^ t := by
  unfold binom
  rw [descPochhammer_eval_eq_prod_range]
  have hprod : (∏ i ∈ range t, ((-1 : ℚ) - (i : ℚ))) = (-1 : ℚ) ^ t * (t.factorial : ℚ) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      ring
  rw [hprod]
  field_simp [Nat.factorial_ne_zero]

/-- Extend a permutation pattern by one step, keeping counts by the rank of its final entry. -/
private def transfer (down : Bool) (n : ℕ) (w : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∑ j ∈ range (n + 1), if (if down then r ≤ j else j < r) then w j else 0

private def weights : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => if r = 0 then 1 else 0
  | n + 1, k, r => transfer (k.testBit n) n (weights n k) r

private lemma weights_frame (n k : ℕ) :
    weights (n + 1) k = transfer (k.testBit n) n (weights n k) := by
  funext r
  rw [weights]

private def evaluate (n : ℕ) (w : ℕ → ℕ) (x : ℕ) : ℕ :=
  ∑ j ∈ range (n + 1), w j * (x - 1 - j).choose (n - j)

private lemma weights_congr {n a b : ℕ} (h : ∀ j < n, a.testBit j = b.testBit j) :
    weights n a = weights n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext r
    simp only [weights_frame, h n (by omega), ih (fun j hj => h j (by omega))]

private lemma evaluate_self (n : ℕ) (w : ℕ → ℕ) :
    evaluate n w (n + 1) = ∑ j ∈ range (n + 1), w j := by
  simp [evaluate]

private lemma evaluate_up (n : ℕ) (w : ℕ → ℕ) (x : ℕ) (hx : n + 2 ≤ x) :
    evaluate (n + 1) (transfer false n w) x = evaluate n w x := by
  have hinner (j : ℕ) (hj : j < n + 1) :
      (∑ r ∈ range (n + 2), if j < r then (x - 1 - r).choose (n + 1 - r) else 0)
          = (x - 1 - j).choose (n - j) := by
    rw [← sum_filter]
    calc
      _ = ∑ i ∈ range (n + 1 - j), (i + (x - (n + 2))).choose (x - (n + 2)) := by
        refine sum_bij (fun r _ => n + 1 - r) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [mem_filter, mem_range] at hr ⊢
          omega
        · intro r hr s hs he
          simp only [mem_filter, mem_range] at hr hs
          omega
        · intro i hi
          refine ⟨n + 1 - i, ?_, ?_⟩
          all_goals simp only [mem_filter, mem_range] at hi ⊢; omega
        · intro r hr
          simp only [mem_filter, mem_range] at hr
          rw [← Nat.choose_symm (show n + 1 - r ≤ x - 1 - r by omega)]
          congr 1 <;> omega
      _ = _ := by
        have hh := Nat.sum_range_add_choose (n - j) (x - (n + 2))
        have hrange : n + 1 - j = n - j + 1 := by omega
        rw [hrange, hh, ← Nat.choose_symm (show x - (n + 2) + 1 ≤ n - j + (x - (n + 2)) + 1 by omega)]
        congr 1 <;> omega
  unfold evaluate transfer
  simp only [Bool.false_eq_true, if_false, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← hinner j (mem_range.mp hj), mul_sum]
  apply sum_congr rfl
  intro r hr
  split <;> simp [*]

private lemma evaluate_transfer_sum (n : ℕ) (w : ℕ → ℕ) (x : ℕ) (hx : n + 2 ≤ x) :
    evaluate (n + 1) (transfer true n w) x + evaluate (n + 1) (transfer false n w) x =
      (evaluate n w (n + 1)) * x.choose (n + 1) := by
  have htotal (r : ℕ) :
      transfer true n w r + transfer false n w r = ∑ j ∈ range (n + 1), w j := by
    unfold transfer
    rw [← sum_add_distrib]
    simp only [if_true, Bool.false_eq_true, if_false]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : r ≤ j
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]
  rw [evaluate_self]
  unfold evaluate
  rw [← sum_add_distrib]
  have hstick :
      (∑ r ∈ range (n + 2), (x - 1 - r).choose (n + 1 - r)) = x.choose (n + 1) := by
    calc
      _ = ∑ i ∈ range (n + 2), (i + (x - (n + 2))).choose (x - (n + 2)) := by
        refine sum_bij (fun r _ => n + 1 - r) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [mem_range] at hr ⊢
          omega
        · intro r hr s hs he
          simp only [mem_range] at hr hs
          omega
        · intro i hi
          refine ⟨n + 1 - i, ?_, ?_⟩
          all_goals simp only [mem_range] at hi ⊢; omega
        · intro r hr
          simp only [mem_range] at hr
          rw [← Nat.choose_symm (show n + 1 - r ≤ x - 1 - r by omega)]
          congr 1 <;> omega
      _ = _ := by
        rw [Nat.sum_range_add_choose (n + 1) (x - (n + 2)),
          ← Nat.choose_symm (show x - (n + 2) + 1 ≤ n + 1 + (x - (n + 2)) + 1 by omega)]
        congr 1 <;> omega
  rw [← hstick, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [← add_mul, htotal]

private lemma integral_evaluation (n : ℕ) :
    ∀ k < 2 ^ n, ∀ x ≥ n + 1, P k (x : ℚ) = (evaluate n (weights n k) x : ℚ) := by
  induction n with
  | zero =>
    intro k hk x hx
    have : k = 0 := by simpa using hk
    subst k
    simp [P_zero, evaluate, weights]
  | succ n ih =>
    intro k hk x hx
    by_cases hlow : k < 2 ^ n
    · rw [weights_frame, Nat.testBit_lt_two_pow hlow, evaluate_up n _ x (by omega)]
      exact ih _ hlow x (by omega)
    · let j := k - 2 ^ n
      have he : k = 2 ^ n + j := by dsimp [j]; omega
      have hj : j < 2 ^ n := by rw [pow_succ] at hk; dsimp [j]; omega
      rw [he, P_top j n hj, binom_nat, ih j hj (n + 1) (by omega), ih j hj x (by omega)]
      rw [weights_frame, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj]
      change _ = (↑(evaluate (n + 1) (transfer true n (weights n (2 ^ n + j))) x) : ℚ)
      rw [weights_congr (fun i hi => Nat.testBit_two_pow_add_gt hi j)]
      have h := evaluate_transfer_sum n (weights n j) x (by omega)
      rw [evaluate_up n _ x (by omega)] at h
      exact_mod_cast (by omega : (evaluate (n + 1) (transfer true n (weights n j)) x : ℤ) =
        (evaluate n (weights n j) (n + 1) : ℤ) * x.choose (n + 1) - evaluate n (weights n j) x).symm

private def total (n : ℕ) (w : ℕ → ℕ) : ℕ := ∑ j ∈ range (n + 1), w j

private def moment (n : ℕ) (w : ℕ → ℕ) : ℕ :=
  ∑ j ∈ range (n + 1), w j * (n + 1 - j)

private lemma moment_evaluate (n : ℕ) (w : ℕ → ℕ) :
    moment n w = evaluate n w (n + 2) := by
  unfold moment evaluate
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [show n + 2 - 1 - j = n - j + 1 by omega, Nat.choose_succ_self_right]
  congr 1
  omega

private lemma transfer_down_zero (n : ℕ) (w : ℕ → ℕ) :
    transfer true n w 0 = total n w := by simp [transfer, total]

private lemma transfer_up_last (n : ℕ) (w : ℕ → ℕ) :
    transfer false n w (n + 1) = total n w := by
  unfold transfer total
  refine sum_congr rfl fun j hj => ?_
  simp [mem_range.mp hj]

private lemma total_pos (n k : ℕ) : 0 < total n (weights n k) := by
  induction n with
  | zero => simp [total, weights]
  | succ n ih =>
    cases hb : k.testBit n
    · have h := single_le_sum (f := weights (n + 1) k) (fun j _ => Nat.zero_le _)
        (mem_range.mpr (by omega : n + 1 < n + 2))
      rw [weights, hb, transfer_up_last] at h
      exact ih.trans_le h
    · have h := single_le_sum (f := weights (n + 1) k) (fun j _ => Nat.zero_le _)
        (mem_range.mpr (by omega : 0 < n + 2))
      rw [weights, hb, transfer_down_zero] at h
      exact ih.trans_le h

private lemma total_up (n : ℕ) (w : ℕ → ℕ) :
    total (n + 1) (transfer false n w) = moment n w := by
  change (∑ j ∈ range (n + 2), transfer false n w j) = _
  rw [moment_evaluate, ← evaluate_self, evaluate_up n _ _ (by omega)]

private lemma moment_up_ge (n : ℕ) (w : ℕ → ℕ) :
    moment n w ≤ moment (n + 1) (transfer false n w) := by
  rw [moment_evaluate, moment_evaluate, evaluate_up n _ _ (by omega)]
  unfold evaluate
  refine sum_le_sum fun j hj => ?_
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))

private lemma moment_up_gt (n : ℕ) (w : ℕ → ℕ) (hn : 0 < n) (hw : 0 < w 0) :
    moment n w < moment (n + 1) (transfer false n w) := by
  rw [moment_evaluate, moment_evaluate, evaluate_up n _ _ (by omega)]
  unfold evaluate
  apply sum_lt_sum
  · intro j hj
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
  · refine ⟨0, mem_range.mpr (by omega), ?_⟩
    simp only [Nat.sub_zero]
    rw [show n + 1 + 2 - 1 = (n + 2) by omega, show n + 2 - 1 = n + 1 by omega]
    apply Nat.mul_lt_mul_of_pos_left _ hw
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change (m + 2).choose (m + 1) < (m + 2 + 1).choose (m + 1)
    rw [Nat.choose_succ_succ' (m + 2) m]
    have := Nat.choose_pos (show m ≤ m + 2 by omega)
    omega

private lemma moment_down_ge (n : ℕ) (w : ℕ → ℕ) :
    moment n w + total n w ≤ moment (n + 1) (transfer true n w) := by
  have hleft : moment n w ≤ total n w * (n + 1) := by
    unfold moment total
    rw [sum_mul]
    exact sum_le_sum fun j _ => Nat.mul_le_mul_left _ (by omega)
  have hright : total n w * (n + 2) ≤ moment (n + 1) (transfer true n w) := by
    unfold moment
    have h := single_le_sum
      (f := fun j => transfer true n w j * (n + 1 + 1 - j))
      (fun j _ => Nat.zero_le _) (mem_range.mpr (by omega : 0 < n + 2))
    simpa [transfer_down_zero] using h
  exact (by rw [Nat.mul_succ]; omega : moment n w + total n w ≤ total n w * (n + 2)).trans hright

private lemma moment_down_gt (n : ℕ) (w : ℕ → ℕ) (hn : 0 < n) (hw : 0 < w n) :
    moment n w + total n w < moment (n + 1) (transfer true n w) := by
  have hleft : moment n w < total n w * (n + 1) := by
    unfold moment total
    rw [sum_mul]
    apply sum_lt_sum
    · exact fun j _ => Nat.mul_le_mul_left _ (by omega)
    · exact ⟨n, mem_range.mpr (by omega), Nat.mul_lt_mul_of_pos_left (by omega) hw⟩
  have hright : total n w * (n + 2) ≤ moment (n + 1) (transfer true n w) := by
    unfold moment
    have h := single_le_sum
      (f := fun j => transfer true n w j * (n + 1 + 1 - j))
      (fun j _ => Nat.zero_le _) (mem_range.mpr (by omega : 0 < n + 2))
    simpa [transfer_down_zero] using h
  exact (by rw [Nat.mul_succ]; omega : moment n w + total n w < total n w * (n + 2)).trans_le hright

private def budget : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => budget n k + if k.testBit n then total n (weights n k) else 0

/-- The weighted sum bounds the total contribution of earlier descents. -/
private lemma budget_le_moment (n k : ℕ) : budget n k ≤ moment n (weights n k) := by
  induction n with
  | zero => simp [budget, moment, weights]
  | succ n ih =>
    cases h : k.testBit n
    · simpa [budget, weights, h] using ih.trans (moment_up_ge n (weights n k))
    · simpa [budget, weights, h] using (Nat.add_le_add_right ih _).trans (moment_down_ge n (weights n k))

private lemma moment_eq_uniform (n k : ℕ) (h : budget n k = moment n (weights n k)) :
    ∀ i < n, k.testBit i = k.testBit (n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hbase := budget_le_moment n k
    have hprev : budget n k = moment n (weights n k) := by
      cases hb : k.testBit n
      · have hmono := moment_up_ge n (weights n k)
        simp [budget, weights_frame, hb] at h
        omega
      · have hmono := moment_down_ge n (weights n k)
        simp [budget, weights_frame, hb] at h
        omega
    intro i hi
    simp only [Nat.add_sub_cancel]
    obtain rfl | hlt := eq_or_lt_of_le (Nat.le_of_lt_succ hi)
    · rfl
    · rw [ih hprev i hlt]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      change k.testBit m = k.testBit (m + 1)
      cases hb : k.testBit (m + 1) <;> cases hp : k.testBit m
      · rfl
      · have hw : 0 < weights (m + 1) k 0 := by
          rw [weights, hp, transfer_down_zero]
          exact total_pos _ _
        have hs := moment_up_gt (m + 1) (weights (m + 1) k) (by omega) hw
        rw [budget, weights_frame (m + 1) k, hb] at h
        simp only [Bool.false_eq_true, if_false, Nat.add_zero] at h
        exact False.elim ((ne_of_lt (hprev.trans_lt hs)) h)
      · have hw : 0 < weights (m + 1) k (m + 1) := by
          rw [weights, hp, transfer_up_last]
          exact total_pos _ _
        have hs := moment_down_gt (m + 1) (weights (m + 1) k) (by omega) hw
        rw [budget, weights_frame (m + 1) k, hb] at h
        rw [← hprev] at hs
        exact False.elim ((ne_of_lt hs) h)
      · rfl

/-- Multiplying the evaluation at minus one by minus one to the power of the length simplifies its update. -/
private def signedValue : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, k => if k.testBit n then signedValue n k + total n (weights n k) else - signedValue n k

private lemma signed_bound (n k : ℕ) : |signedValue n k| ≤ (budget n k : ℤ) := by
  induction n with
  | zero => simp [signedValue, budget]
  | succ n ih =>
    cases hb : k.testBit n
    · simpa [signedValue, budget, hb] using ih
    · simp only [signedValue, budget, hb, if_true, Nat.cast_add]
      have hnonneg : 0 ≤ (total n (weights n k) : ℤ) := by positivity
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hnonneg]; omega)

private lemma signed_after_down (n k : ℕ) (hb : k.testBit n = true) : 0 ≤ signedValue (n + 1) k := by
  induction n with
  | zero => simp [signedValue, hb, total, weights]
  | succ n ih =>
    cases hp : k.testBit n
    · have he : total (n + 1) (weights (n + 1) k) = moment n (weights n k) := by
        rw [weights_frame, hp]
        exact total_up _ _
      have hbound := (abs_le.mp (signed_bound n k)).2
      have hm := budget_le_moment n k
      simp [signedValue, hb, hp, he]
      omega
    · have hnonneg := ih hp
      rw [signedValue, hb]
      change 0 ≤ signedValue (n + 1) k + (total (n + 1) (weights (n + 1) k) : ℤ)
      omega

private lemma signed_congr {n a b : ℕ} (h : ∀ j < n, a.testBit j = b.testBit j) :
    signedValue n a = signedValue n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh : ∀ j < n, a.testBit j = b.testBit j := fun j hj => h j (by omega)
    simp only [signedValue, h n (by omega), ih hh, weights_congr hh]

private lemma signed_eq_P (n : ℕ) : ∀ k < 2 ^ n,
    (signedValue n k : ℚ) = (-1) ^ n * P k (-1) := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst k
    simp [signedValue, P_zero]
  | succ n ih =>
    intro k hk
    by_cases hlow : k < 2 ^ n
    · rw [signedValue, Nat.testBit_lt_two_pow hlow]
      change (↑(-signedValue n k) : ℚ) = _
      rw [Int.cast_neg, ih k hlow, pow_succ]
      ring
    · let j := k - 2 ^ n
      have he : k = 2 ^ n + j := by dsimp [j]; omega
      have hj : j < 2 ^ n := by rw [pow_succ] at hk; dsimp [j]; omega
      rw [he, P_top j n hj, binom_neg_one, integral_evaluation n j hj (n + 1) le_rfl, evaluate_self]
      rw [signedValue, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj]
      change (↑(signedValue n (2 ^ n + j) + (total n (weights n (2 ^ n + j)) : ℤ)) : ℚ) = _
      rw [signed_congr (fun i hi => Nat.testBit_two_pow_add_gt hi j),
        weights_congr (fun i hi => Nat.testBit_two_pow_add_gt hi j), Int.cast_add,
        Int.cast_natCast, ih j hj]
      have hpow : ((-1 : ℚ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
        rw [← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by omega, pow_mul]
        simp
      calc
        _ = ((-1 : ℚ) ^ n) * P j (-1) + ↑(total n (weights n j)) := rfl
        _ = (-1 : ℚ) ^ (n + 1) *
            (↑(total n (weights n j)) * (-1) ^ (n + 1) - P j (-1)) := by
          rw [mul_sub, mul_left_comm, hpow, mul_one, pow_succ]
          ring

private lemma weights_uniform (n k : ℕ) (b : Bool) (hb : ∀ i < n, k.testBit i = b) :
    ∀ j ≤ n, weights n k j = if j = (if b then 0 else n) then 1 else 0 := by
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    intro j hj
    have hi := ih (fun i hi => hb i (by omega))
    cases b
    · rw [weights, hb n (by omega)]
      unfold transfer
      have hsum :
          (∑ i ∈ range (n + 1), if i < j then weights n k i else 0) = if n < j then 1 else 0 := by
        rw [sum_eq_single n]
        · simp [hi n le_rfl]
        · intro i hi' hne
          have hi'' := mem_range.mp hi'
          simp [hi i (by omega), hne]
        · simp
      change (∑ i ∈ range (n + 1), if i < j then weights n k i else 0) =
        (if j=n + 1 then 1 else 0)
      rw [hsum]
      simp [show (n < j) ↔ j = n + 1 by omega]
    · rw [weights, hb n (by omega)]
      unfold transfer
      change (∑ i ∈ range (n + 1), if j ≤ i then weights n k i else 0) =
        (if j=0 then 1 else 0)
      rw [sum_eq_single 0]
      · simp [hi 0 (by omega)]
      · intro i hi' hne
        have hi'' := mem_range.mp hi'
        simp [hi i (by omega), hne]
      · simp

private lemma totals_uniform (n k : ℕ) (b : Bool) (hb : ∀ i < n, k.testBit i = b) :
    total n (weights n k) = 1 ∧ moment n (weights n k) = (if b then n + 1 else 1) := by
  let r := if b then 0 else n
  have hr : r ≤ n := by cases b <;> simp [r]
  constructor
  · unfold total
    rw [sum_eq_single r]
    · simp [weights_uniform n k b hb r hr, r]
    · intro j hj ne
      exact if_neg ne
        |> (weights_uniform n k b hb j (Nat.le_of_lt_succ (mem_range.mp hj))).trans
    · simp [mem_range.mpr (Nat.lt_succ_of_le hr)]
  · unfold moment
    rw [sum_eq_single r]
    · rw [weights_uniform n k b hb r hr, if_pos rfl, one_mul]
      cases b <;> simp [r]
    · intro j hj ne
      rw [weights_uniform n k b hb j (Nat.le_of_lt_succ (mem_range.mp hj)), if_neg ne, zero_mul]
    · simp [mem_range.mpr (Nat.lt_succ_of_le hr)]

private lemma signed_uniform (n k : ℕ) (b : Bool) (hb : ∀ i < n, k.testBit i = b) :
    signedValue n k = if b then (n + 1 : ℤ) else (-1) ^ n := by
  induction n with
  | zero => cases b <;> simp [signedValue]
  | succ n ih =>
    have hi := ih (fun i hi => hb i (by omega))
    have ht := (totals_uniform n k b (fun i hi => hb i (by omega))).1
    rw [signedValue, hb n (by omega), hi, ht]
    cases b <;> simp [pow_succ]

private lemma binary_ext {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ i < n, a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact h i hi
  · have hn := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : n ≤ i)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hn), Nat.testBit_lt_two_pow (hb.trans_le hn)]

private lemma bits_before_top_zero (n j : ℕ) (hj : j < 2 ^ (n + 1))
    (hz : j.testBit n = false) (hb : ∀ l < n, j.testBit l = false) : j = 0 := by
  apply binary_ext hj (by positivity)
  intro i hi
  obtain rfl | hlt := eq_or_lt_of_le (Nat.le_of_lt_succ hi)
  · simp [hz]
  · simp [hb i hlt]

private lemma bits_before_top_one (n j : ℕ) (hj : j < 2 ^ (n + 1))
    (hz : j.testBit n = false) (hb : ∀ l < n, j.testBit l = true) :
    j = 2 ^ n - 1 := by
  have hp : 2 ^ n - 1 < 2 ^ (n + 1) := by
    rw [pow_succ]
    have : 0 < 2 ^ n := by positivity
    omega
  apply binary_ext hj hp
  intro i hi
  obtain rfl | hlt := eq_or_lt_of_le (Nat.le_of_lt_succ hi)
  · simp [hz]
  · simp [hlt, hb i hlt]

private lemma signed_top_zero (n j : ℕ) (hj : j < 2 ^ (n + 1)) :
    signedValue (n + 2) (2 ^ (n + 1) + j) = 0 ↔ (j=0 ∧ Even n) ∨ j=2 ^ n - 1 := by
  let k := 2 ^ (n + 1) + j
  have htop : k.testBit (n + 1) = true := by
    simp [k, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj]
  have hbefore (i : ℕ) (hi : i < n + 1) : k.testBit i = j.testBit i :=
    Nat.testBit_two_pow_add_gt hi j
  rw [show 2 ^ (n + 1) + j = k from rfl, signedValue, htop, if_pos rfl]
  constructor
  · intro hzero
    have hprev : k.testBit n = false := by
      cases hb : k.testBit n
      · rfl
      · have hp := signed_after_down n k hb
        have ht := total_pos (n + 1) k
        omega
    have he : total (n + 1) (weights (n + 1) k) = moment n (weights n k) := by
      rw [weights_frame, hprev]
      exact total_up _ _
    rw [signedValue, hprev] at hzero
    change - signedValue n k + (total (n + 1) (weights (n + 1) k) : ℤ) = 0 at hzero
    rw [he] at hzero
    have hab := (abs_le.mp (signed_bound n k)).2
    have hle := budget_le_moment n k
    have hEq : budget n k = moment n (weights n k) := by omega
    have hu := moment_eq_uniform n k hEq
    cases hb : k.testBit (n - 1)
    · have huni : ∀ i < n, k.testBit i = false := fun i hi => (hu i hi).trans hb
      left
      refine ⟨bits_before_top_zero n j hj ((hbefore n (by omega)).symm.trans hprev)
        (fun i hi => (hbefore i (by omega)).symm.trans (huni i hi)), ?_⟩
      rw [(totals_uniform n k false huni).2, signed_uniform n k false huni] at hzero
      have hpow : (-1 : ℤ) ^ n = 1 := by simp at hzero; omega
      exact (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)).mp hpow
    · have huni : ∀ i < n, k.testBit i = true := fun i hi => (hu i hi).trans hb
      exact Or.inr (bits_before_top_one n j hj ((hbefore n (by omega)).symm.trans hprev)
        (fun i hi => (hbefore i (by omega)).symm.trans (huni i hi)))
  · rintro (⟨rfl, hn⟩ | heq)
    · have hprev : k.testBit n = false := by simpa using hbefore n (by omega)
      have huni : ∀ i < n, k.testBit i = false := fun i hi => by simpa using hbefore i (by omega)
      have hmo : total (n + 1) (weights (n + 1) k) = 1 := by
        rw [weights_frame, hprev, total_up]
        exact (totals_uniform n k false huni).2
      rw [signedValue, hprev, hmo, signed_uniform n k false huni]
      simp [hn.neg_one_pow]
    · have hprev : k.testBit n = false := by rw [hbefore n (by omega), heq]; simp
      have huni : ∀ i < n, k.testBit i = true := by
        intro i hi
        rw [hbefore i (by omega), heq, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hi
      have hmo : total (n + 1) (weights (n + 1) k) = n + 1 := by
        rw [weights_frame, hprev, total_up]
        exact (totals_uniform n k true huni).2
      rw [signedValue, hprev, hmo, signed_uniform n k true huni]
      simp

private lemma top_criterion (n j : ℕ) (hj : j < 2 ^ (n + 1)) :
    IsTerm (2 ^ (n + 1) + j) ↔ (j=0 ∧ Even n) ∨ j=2 ^ n - 1 := by
  let k := 2 ^ (n + 1) + j
  have hk : k < 2 ^ (n + 2) := by
    dsimp [k]
    rw [pow_succ (2 : ℕ) (n + 1)]
    omega
  have h := signed_eq_P (n + 2) k hk
  have hzero : signedValue (n + 2) k = 0 ↔ IsTerm k := by
    unfold IsTerm
    rw [← Int.cast_eq_zero (α := ℚ), h, mul_eq_zero]
    simp
  exact hzero.symm.trans (signed_top_zero n j hj)

/-- A root occurs at an odd power of two or at one below three times a power of two. -/
private lemma term_classification (k : ℕ) :
    IsTerm k ↔ (∃ n : ℕ, k = 3 * 2 ^ n - 1) ∨ (∃ n : ℕ, k = 2 ^ (2 * n + 1)) := by
  constructor
  · intro hk
    have hne : k ≠ 0 := by
      rintro rfl
      simp [IsTerm, P_zero] at hk
    have hlow : 2 ^ (Nat.log 2 k) ≤ k := Nat.pow_log_le_self 2 hne
    have hhi : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
    generalize he : Nat.log 2 k = n at hlow hhi
    cases n with
    | zero =>
      have he : k = 1 := by norm_num at hlow hhi; omega
      subst k
      have hc := signed_eq_P 1 1 (by decide)
      have hz : signedValue 1 1 = 2 := by decide
      have hh : P 1 (-1) = 0 := hk
      rw [hh, hz, mul_zero] at hc
      norm_num at hc
    | succ n =>
      let j := k - 2 ^ (n + 1)
      have he : k = 2 ^ (n + 1) + j := by dsimp [j]; omega
      have hj : j < 2 ^ (n + 1) := by
        rw [pow_succ (2 : ℕ) (n + 1)] at hhi
        dsimp [j]
        omega
      rw [he] at hk
      rcases (top_criterion n j hj).mp hk with ⟨hj0, ⟨m, hm⟩⟩ | hform
      · refine Or.inr ⟨m, ?_⟩
        rw [he, hj0, add_zero, show n + 1=2 * m + 1 by omega]
      · refine Or.inl ⟨n, ?_⟩
        rw [he, hform, pow_succ]
        have : 0 < 2 ^ n := by positivity
        omega
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · have hpos : 0 < 2 ^ n := by positivity
      have hj : 2 ^ n - 1 < 2 ^ (n + 1) := by rw [pow_succ]; omega
      convert (top_criterion n (2 ^ n - 1) hj).mpr (Or.inr rfl) using 1
      rw [pow_succ]
      omega
    · have h := (top_criterion (2 * n) 0 (by positivity)).mpr (Or.inl ⟨rfl, ⟨n, by omega⟩⟩)
      simpa using h

private def termFormula (i : ℕ) : ℕ :=
  if i % 3 = 0 then 3 * 4 ^ (i / 3) - 1 else
  if i % 3 = 1 then 6 * 4 ^ (i / 3) - 1 else 8 * 4 ^ (i / 3)

@[simp] private lemma term_zero (n : ℕ) : termFormula (3 * n) = 3 * 4 ^ n - 1 := by
  simp [termFormula, show 3 * n / 3=n by omega, show 3 * n % 3=0 by omega]

@[simp] private lemma term_one (n : ℕ) : termFormula (3 * n + 1) = 6 * 4 ^ n - 1 := by
  simp [termFormula, show (3 * n + 1) / 3=n by omega, show (3 * n + 1) % 3=1 by omega]

@[simp] private lemma term_two (n : ℕ) : termFormula (3 * n + 2) = 8 * 4 ^ n := by
  simp [termFormula, show (3 * n + 2) / 3=n by omega, show (3 * n + 2) % 3=2 by omega]

private lemma split_three (i : ℕ) :
    i=3 * (i / 3) ∨ i=3 * (i / 3) + 1 ∨ i=3 * (i / 3) + 2 := by omega

private lemma term_strict : StrictMono termFormula := by
  apply strictMono_nat_of_lt_succ
  intro i
  let n := i / 3
  have hp : 0 < 4 ^ n := by positivity
  rcases split_three i with h | h | h
  · rw [show i=3 * n from h, term_zero, term_one]
    omega
  · rw [show i=3 * n + 1 from h, term_one, show 3 * n + 1 + 1=3 * n + 2 by omega, term_two]
    omega
  · rw [show i=3 * n + 2 from h, term_two, show 3 * n + 2 + 1=3 * (n + 1) by omega, term_zero, pow_succ]
    omega

private lemma term_range (k : ℕ) : k ∈ Set.range termFormula ↔ IsTerm k := by
  rw [term_classification]
  constructor
  · rintro ⟨i, rfl⟩
    let n := i / 3
    rcases split_three i with h | h | h
    · rw [show i=3 * n from h, term_zero]
      left
      exact ⟨2 * n, by rw [pow_mul]; rfl⟩
    · rw [show i=3 * n + 1 from h, term_one]
      left
      refine ⟨2 * n + 1, ?_⟩
      rw [pow_succ, pow_mul]
      simp only [show (2:ℕ) ^ 2=4 by decide]
      ring_nf
    · rw [show i=3 * n + 2 from h, term_two]
      right
      refine ⟨n + 1, ?_⟩
      rw [show 2 * (n + 1) + 1=2 * n + 3 by omega, pow_add, pow_mul]
      norm_num [mul_comm]
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · have he : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
      have hp : (4 : ℕ) ^ (n / 2) = 2 ^ (2 * (n / 2)) := (pow_mul (2 : ℕ) 2 (n / 2)).symm
      rcases he with h | h
      · refine ⟨3 * (n / 2), ?_⟩
        rw [term_zero, hp, ← h]
      · refine ⟨3 * (n / 2) + 1, ?_⟩
        rw [term_one, hp]
        conv_rhs => rw [h, pow_succ]
        omega
    · cases n with
      | zero => exact ⟨0, by decide⟩
      | succ n =>
        refine ⟨3 * n + 2, ?_⟩
        rw [term_two, show 2 * (n + 1) + 1=2 * n + 3 by omega, pow_add, pow_mul]
        norm_num [mul_comm]

private lemma nth_term : Nat.nth IsTerm = termFormula := by
  have hinf : (Set.ofPred IsTerm).Infinite := by
    have he : Set.ofPred IsTerm = Set.range termFormula := by ext; exact (term_range _).symm
    rw [he]
    exact Set.infinite_range_of_injective term_strict.injective
  funext n
  symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn termFormula
  · intro k hk
    obtain ⟨j, hj⟩ := (term_range k).mpr hk
    exact ⟨j, fun hf => (hinf hf).elim, hj⟩
  · intro j _
    exact (term_range _).mp ⟨j, rfl⟩
  · exact term_strict.strictMonoOn _
  · exact fun hf => (hinf hf).elim

private lemma term_recurrence (i : ℕ) :
    termFormula (i + 6) + 4 * termFormula i = 5 * termFormula (i + 3) := by
  let n := i / 3
  have hp : 0 < 4 ^ n := by positivity
  rcases split_three i with h | h | h
  · rw [show i=3 * n from h, show 3 * n + 6=3 * (n + 2) by omega, show 3 * n + 3=3 * (n + 1) by omega]
    simp only [term_zero, pow_succ]
    omega
  · rw [show i=3 * n + 1 from h, show 3 * n + 1 + 6=3 * (n + 2) + 1 by omega, show 3 * n + 1 + 3=3 * (n + 1) + 1 by omega]
    simp only [term_one, pow_succ]
    omega
  · rw [show i=3 * n + 2 from h, show 3 * n + 2 + 6=3 * (n + 2) + 2 by omega, show 3 * n + 2 + 3=3 * (n + 1) + 2 by omega]
    simp only [term_two, pow_succ]
    omega

open PowerSeries in
private lemma coeff_C_mul_X_one (a : ℚ) (n : ℕ) :
    coeff n (C a * X) = if n = 1 then a else 0 := by
  simpa only [pow_one] using coeff_C_mul_X_pow a 1 n

open PowerSeries in
private lemma form_series :
    (PowerSeries.mk fun i => (Nat.nth IsTerm i : ℚ)) * (1 - 5 * X ^ 3 + 4 * X ^ 6) =
      2 + 5 * X + 8 * X ^ 2 + X ^ 3 - 2 * X ^ 4 - 8 * X ^ 5 := by
  rw [nth_term, mul_add, mul_sub, mul_one, ← mul_assoc, ← mul_assoc]
  rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) from (map_ofNat C 2).symm,
    show (4 : PowerSeries ℚ) = C (4 : ℚ) from (map_ofNat C 4).symm,
    show (5 : PowerSeries ℚ) = C (5 : ℚ) from (map_ofNat C 5).symm,
    show (8 : PowerSeries ℚ) = C (8 : ℚ) from (map_ofNat C 8).symm]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mul_C, coeff_mk,
    coeff_C, coeff_X_pow, coeff_C_mul_X_one]
  by_cases hn : n < 6
  · interval_cases n <;> norm_num [termFormula]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have eq3 : m + 6 - 3=m + 3 := by omega
    have eq6 : m + 6 - 6=m := by omega
    simp only [if_pos (by omega : 3 ≤ m + 6), if_pos (by omega : 6 ≤ m + 6), eq3, eq6]
    simp only [if_neg (by omega : m + 6 ≠ 0), if_neg (by omega : m + 6 ≠ 1),
      if_neg (by omega : m + 6 ≠ 3), if_pos (by omega : 2 ≤ m + 6),
      if_pos (by omega : 4 ≤ m + 6), if_pos (by omega : 5 ≤ m + 6),
      if_neg (by omega : m + 6 - 2 ≠ 0), if_neg (by omega : m + 6 - 4 ≠ 0),
      if_neg (by omega : m + 6 - 5 ≠ 0), add_zero, sub_zero]
    have h := congrArg (fun t : ℕ => (t : ℚ)) (term_recurrence m)
    push_cast at h
    linarith

end OMA.P_oeis_a264613

open OMA.P_oeis_a264613 in
theorem OMA.solution : type_of% @OMA.S_oeis_a264613.main := by
  exact form_series
