import OMAStatements.S_oeis_a339752
import Mathlib

namespace OMA.P_oeis_a339752

open OMA.S_oeis_a339752

private def digitIndicator (d w n : ℕ) : ℕ :=
  if w ≤ n ∧ n / w % 10 = d then 1 else 0

-- Count a digit in padded integers in the half-open interval [0, u).
private def padded (d w u : ℕ) : ℕ :=
  u / (10 * w) * w + min w (u % (10 * w) - d * w)

-- Remove the first block of zeros at each place.
private def placeCount (d w n : ℕ) : ℕ :=
  padded d w (n + 1) - if d = 0 then w else 0

private theorem padded_step {d w u : ℕ} (hd : d < 10) (hw : 0 < w) :
    padded d w (u + 1) = padded d w u +
      if u % (10 * w) / w = d then 1 else 0 := by
  have hp : 0 < 10 * w := by omega
  have h1 : 1 < 10 * w := by omega
  have hend : d * w + w ≤ 10 * w := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right w (by omega)
  have hr := Nat.mod_lt u hp
  have heq : u % (10 * w) / w = d ↔
      d * w ≤ u % (10 * w) ∧ u % (10 * w) < d * w + w := by
    rw [Nat.div_eq_iff hw]
    omega
  unfold padded
  rw [Nat.add_div hp, Nat.add_mod u 1 (10 * w), Nat.div_eq_of_lt h1, Nat.add_zero,
    Nat.mod_eq_of_lt h1]
  simp only [heq]
  by_cases hwrap : u % (10 * w) + 1 < 10 * w
  · rw [if_neg (by omega : ¬ 10 * w ≤ u % (10 * w) + 1), Nat.add_zero,
      Nat.mod_eq_of_lt hwrap]
    by_cases hlo : d * w ≤ u % (10 * w)
    · by_cases hhi : u % (10 * w) < d * w + w
      · rw [if_pos (And.intro hlo hhi), min_eq_right (by omega : u % (10 * w) + 1 - d * w ≤ w),
          min_eq_right (by omega : u % (10 * w) - d * w ≤ w)]
        omega
      · rw [if_neg (by omega : ¬ (d * w ≤ u % (10 * w) ∧ u % (10 * w) < d * w + w)),
          min_eq_left (by omega : w ≤ u % (10 * w) + 1 - d * w),
          min_eq_left (by omega : w ≤ u % (10 * w) - d * w), Nat.add_zero]
    · rw [if_neg (by omega : ¬ (d * w ≤ u % (10 * w) ∧ u % (10 * w) < d * w + w)),
        Nat.sub_eq_zero_of_le (by omega : u % (10 * w) + 1 ≤ d * w),
        Nat.sub_eq_zero_of_le (by omega : u % (10 * w) ≤ d * w), Nat.add_zero]
  · have hh : u % (10 * w) + 1 = 10 * w := by omega
    rw [if_pos (by omega : 10 * w ≤ u % (10 * w) + 1), hh, Nat.mod_self, Nat.zero_sub,
      Nat.min_zero, Nat.add_zero, Nat.add_mul, Nat.one_mul]
    by_cases hhi : u % (10 * w) < d * w + w
    · have hlo : d * w ≤ u % (10 * w) := by omega
      rw [if_pos (And.intro hlo hhi), min_eq_right (by omega : u % (10 * w) - d * w ≤ w)]
      omega
    · rw [if_neg (by omega : ¬ (d * w ≤ u % (10 * w) ∧ u % (10 * w) < d * w + w)),
        min_eq_left (by omega : w ≤ u % (10 * w) - d * w), Nat.add_zero]

private theorem place_zero_of_lt {d w n : ℕ} (hn : n < w) : placeCount d w n = 0 := by
  have hlt : n + 1 < 10 * w := by omega
  unfold placeCount padded
  rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.zero_mul, Nat.zero_add]
  by_cases hd : d = 0
  · simp only [hd, Nat.zero_mul, Nat.sub_zero]
    exact Nat.sub_eq_zero_of_le (min_le_left _ _)
  · have hmul : w ≤ d * w := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right w (show 1 ≤ d by omega)
    simp [hd, Nat.sub_eq_zero_of_le (by omega : n + 1 ≤ d * w)]

private theorem padded_zero_ge {w u : ℕ} (hw : 0 < w) (hu : w ≤ u) :
    w ≤ padded 0 w u := by
  unfold padded
  by_cases hp : u < 10 * w
  · simp [Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp, min_eq_left hu]
  · have hq : 1 ≤ u / (10 * w) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hmul : w ≤ u / (10 * w) * w := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right w hq
    omega

private theorem place_step {d w n : ℕ} (hd : d < 10) (hw : 0 < w) :
    placeCount d w (n + 1) = placeCount d w n + digitIndicator d w (n + 1) := by
  by_cases hn : w ≤ n + 1
  · have h := padded_step (u := n + 1) hd hw
    simp only [Nat.mod_mul_left_div_self] at h
    unfold placeCount digitIndicator
    simp only [h, hn, true_and]
    by_cases hzero : d = 0
    · subst d
      have hbase := padded_zero_ge hw hn
      simp only [if_true]
      omega
    · simp [hzero]
  · rw [place_zero_of_lt (by omega : n + 1 < w), place_zero_of_lt (by omega : n < w)]
    simp [digitIndicator, hn]

private theorem digitCount_eq_sum (d k n : ℕ) (hn : n < 10 ^ k) :
    digitCount d n = ∑ j ∈ Finset.range k, digitIndicator d (10 ^ j) n := by
  induction k generalizing n with
  | zero =>
    have heq : n = 0 := by simpa using hn
    simp [heq, digitCount]
  | succ k ih =>
    by_cases hz : n = 0
    · subst n
      simp [digitCount, digitIndicator]
    · have hdiv : n / 10 < 10 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < (10 : ℕ))]
        simpa only [pow_succ] using hn
      unfold digitCount
      rw [Nat.digits_eq_cons_digits_div (by decide) hz, List.count_cons]
      simp only [beq_iff_eq]
      change digitCount d (n / 10) + _ = _
      rw [ih _ hdiv, Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        have hplace : 10 ^ j ≤ n / 10 ↔ 10 ^ (j + 1) ≤ n := by
          rw [Nat.le_div_iff_mul_le (by decide : 0 < (10 : ℕ)), pow_succ]
        have hquot : n / 10 / 10 ^ j = n / 10 ^ (j + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        simp only [digitIndicator, hplace, hquot]
      · simp [digitIndicator, Nat.one_le_iff_ne_zero.mpr hz]

private theorem cumulative_eq_sum (d n k : ℕ) (hd : d < 10) (hn : n < 10 ^ k) :
    cumulative d n = ∑ j ∈ Finset.range k, placeCount d (10 ^ j) n := by
  induction n with
  | zero =>
    simp only [cumulative]
    rw [Finset.sum_eq_zero (fun j _ ↦ place_zero_of_lt (pow_pos (by decide) j))]
  | succ n ih =>
    rw [cumulative, ih (by omega), digitCount_eq_sum d k (n + 1) hn,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ ↦ (place_step hd (pow_pos (by decide) j)).symm)

private def placeSum (d n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => placeSum d n k + placeCount d (10 ^ k) n

private theorem placeSum_eq (d n k : ℕ) :
    placeSum d n k = ∑ j ∈ Finset.range k, placeCount d (10 ^ j) n := by
  induction k with
  | zero => simp [placeSum]
  | succ k ih => simp [placeSum, Finset.sum_range_succ, ih]

private def fastTotal (d n : ℕ) : ℕ := placeSum d n (Nat.log 10 n + 1)

private theorem fastTotal_eq {d : ℕ} (hd : d < 10) (n : ℕ) :
    fastTotal d n = cumulative d n := by
  rw [fastTotal, placeSum_eq]
  exact (cumulative_eq_sum d n _ hd (Nat.lt_pow_succ_log_self (by decide) n)).symm

private theorem ten_place_bound {d w n : ℕ} (hw : 0 < w) :
    n + 1 ≤ 10 * placeCount d w n + 20 * w := by
  have hr := Nat.mod_lt (n + 1) (show 0 < 10 * w by omega)
  have hdiv := Nat.mod_add_div (n + 1) (10 * w)
  rw [show (10 * w) * ((n + 1) / (10 * w)) = 10 * (((n + 1) / (10 * w)) * w)
    by ac_rfl] at hdiv
  unfold placeCount padded
  split <;> omega

private theorem past_bound {d n : ℕ} (hd : d < 10) (hn : 10^12 ≤ n) :
    n < cumulative d (n - 1) := by
  have hlog : 11 ≤ Nat.log 10 (n - 1) + 1 := by
    have hh : 10 ^ 10 ≤ n - 1 := by omega
    have := Nat.le_log_of_pow_le (by decide : 1 < (10 : ℕ)) hh
    omega
  have hsum : (∑ j ∈ Finset.range 11, n) ≤
      ∑ j ∈ Finset.range 11, (10 * placeCount d (10 ^ j) (n - 1) + 20 * (10 ^ j)) := by
    apply Finset.sum_le_sum
    intro j _
    have hb := ten_place_bound (d := d) (n := n - 1) (pow_pos (by decide : 0 < (10 : ℕ)) j)
    omega
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hw : (∑ j ∈ Finset.range 11, (10 : ℕ)^j) = 11111111111 := by decide
  rw [hw] at hsum
  have hle : (∑ j ∈ Finset.range 11, placeCount d (10 ^ j) (n - 1)) ≤ cumulative d (n - 1) := by
    rw [← fastTotal_eq hd, fastTotal, placeSum_eq]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hlog)
  omega

private theorem cumulative_mono (d : ℕ) : Monotone (cumulative d) :=
  monotone_nat_of_le_succ (fun _ ↦ Nat.le_add_right _ _)

-- Monotonicity excludes an entire interval when either endpoint bound fails.
private def clear (d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, l, r => !(decide (l ≤ r ∧ fastTotal d (l - 1) < r ∧ l ≤ fastTotal d r))
  | k + 1, l, r =>
    if l ≤ r ∧ fastTotal d (l - 1) < r ∧ l ≤ fastTotal d r then
      let m := l + (r - l) / 2
      clear d k l m && clear d k (m + 1) r
    else true

private theorem clear_sound {d n : ℕ} (hd : d < 10)
    (hbefore : cumulative d (n - 1) < n) (hafter : n ≤ cumulative d n)
    {fuel l r : ℕ} (hl : l ≤ n) (hr : n ≤ r) :
    clear d fuel l r = false := by
  induction fuel generalizing l r with
  | zero =>
    simp only [clear, fastTotal_eq hd]
    have h₁ := cumulative_mono d (Nat.sub_le_sub_right hl 1)
    have h₂ := cumulative_mono d hr
    have hkeep : l ≤ r ∧ cumulative d (l - 1) < r ∧ l ≤ cumulative d r :=
      ⟨hl.trans hr, by omega, by omega⟩
    simp [hkeep]
  | succ k ih =>
    simp only [clear, fastTotal_eq hd]
    have h₁ := cumulative_mono d (Nat.sub_le_sub_right hl 1)
    have h₂ := cumulative_mono d hr
    rw [if_pos (show l ≤ r ∧ cumulative d (l - 1) < r ∧ l ≤ cumulative d r from
      ⟨hl.trans hr, by omega, by omega⟩)]
    let m := l + (r - l) / 2
    by_cases hm : n ≤ m
    · simp [ih hl hm, m]
    · have hml : m + 1 ≤ n := by omega
      simp [ih hml hr, m]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
private theorem clear_verified (d : ℕ) (hd : d < 10) :
    clear d 40 100559404367 (10^12) = true := by
  interval_cases d <;> decide +kernel

private theorem greatest_hit : Coincidence 100559404366 := by
  refine ⟨by decide, 0, by decide, ?_⟩
  rw [← fastTotal_eq (d := 0) (by decide), ← fastTotal_eq (d := 0) (by decide)]
  decide +kernel

end OMA.P_oeis_a339752

open OMA.S_oeis_a339752 OMA.P_oeis_a339752 in
theorem OMA.solution : type_of% @OMA.S_oeis_a339752.main := by
  refine ⟨greatest_hit, ?_⟩
  intro n hn
  obtain ⟨_, d, hd, hbefore, hafter⟩ := (show Coincidence n from hn)
  by_contra! h
  have hbound : n ≤ 10^12 := by
    by_contra! hh
    exact (not_lt_of_ge (past_bound hd hh.le).le) hbefore
  have hclear := clear_sound hd hbefore hafter (fuel := 40) (l := 100559404367)
    (r := 10^12) (by omega) hbound
  rw [clear_verified d hd] at hclear
  exact Bool.noConfusion hclear
