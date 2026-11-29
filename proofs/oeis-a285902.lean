import OMAStatements.S_oeis_a285902
import Mathlib

namespace OMA.P_oeis_a285902

open OMA.S_oeis_a285902

private def divisorPrefix (j k : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter fun d => d ∈ j.divisors).card

private lemma divisorPrefix_succ (j k : ℕ) :
    divisorPrefix j (k + 1) = divisorPrefix j k + if k + 1 ∈ j.divisors then 1 else 0 := by
  unfold divisorPrefix
  rw [Finset.range_add_one (n := k + 1), Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem]
    simp
  · omega

private lemma width_add_prefix (j k : ℕ) :
    width j k + divisorPrefix j (k / 2) = divisorPrefix j k := by
  have hWidth : ((j.divisors.filter fun d => d ≤ k).filter fun d => k < 2 * d).card =
      width j k := by rw [Finset.filter_filter, width]
  have hLow : (j.divisors.filter fun d => d ≤ k).filter (fun d => ¬ k < 2 * d) =
      (Finset.range (k / 2 + 1)).filter (fun d => d ∈ j.divisors) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hd, hdk⟩, hsmall⟩
      exact ⟨by omega, hd⟩
    · rintro ⟨hsmall, hd⟩
      exact ⟨⟨hd, by omega⟩, by omega⟩
  have hAll : j.divisors.filter (fun d => d ≤ k) =
      (Finset.range (k + 1)).filter (fun d => d ∈ j.divisors) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_comm]
  have h := Finset.card_filter_add_card_filter_not
    (s := j.divisors.filter (fun d => d ≤ k)) (fun d => k < 2 * d)
  rw [hWidth, hLow, hAll] at h
  exact h

private lemma drop_odd (j k : ℕ) (hk : 0 < k) (hodd : k % 2 ≠ 0) :
    width j (k - 1) - width j k = 0 := by
  have hStep : k - 1 + 1 = k := by omega
  have hHalf : (k - 1) / 2 = k / 2 := by omega
  have hPrefix := divisorPrefix_succ j (k - 1)
  rw [hStep] at hPrefix
  have hOld := width_add_prefix j (k - 1)
  have hNew := width_add_prefix j k
  rw [hHalf] at hOld
  omega

private lemma drop_even (j t : ℕ) (hj : j ≠ 0) (ht : 0 < t) :
    width j (2 * t - 1) - width j (2 * t) = if t ∣ j ∧ ¬ (2 * t) ∣ j then 1 else 0 := by
  have hStep : 2 * t - 1 + 1 = 2 * t := by omega
  have hHalfStep : t - 1 + 1 = t := by omega
  have hHalfOld : (2 * t - 1) / 2 = t - 1 := by omega
  have hHalfNew : (2 * t) / 2 = t := by omega
  have hPrefix : divisorPrefix j (2 * t) =
      divisorPrefix j (2 * t - 1) + if 2 * t ∈ j.divisors then 1 else 0 := by
    simpa only [hStep] using divisorPrefix_succ j (2 * t - 1)
  have hHalfPrefix : divisorPrefix j t =
      divisorPrefix j (t - 1) + if t ∈ j.divisors then 1 else 0 := by
    simpa only [hHalfStep] using divisorPrefix_succ j (t - 1)
  have hOld := width_add_prefix j (2 * t - 1)
  have hNew := width_add_prefix j (2 * t)
  rw [hHalfOld] at hOld
  rw [hHalfNew] at hNew
  have hMem (d : ℕ) : d ∈ j.divisors ↔ d ∣ j :=
    Nat.mem_divisors.trans (and_iff_left hj)
  by_cases hLarge : 2 * t ∈ j.divisors
  · have hEven := (hMem (2 * t)).mp hLarge
    have hSmall := (hMem t).mpr ((dvd_mul_left t 2).trans hEven)
    rw [if_pos hLarge] at hPrefix
    rw [if_pos hSmall] at hHalfPrefix
    rw [if_neg (fun h => h.2 hEven)]
    omega
  · have hNotEven : ¬ (2 * t) ∣ j := fun h => hLarge ((hMem (2 * t)).mpr h)
    rw [if_neg hLarge] at hPrefix
    by_cases hSmall : t ∈ j.divisors
    · rw [if_pos hSmall] at hHalfPrefix
      rw [if_pos ⟨(hMem t).mp hSmall, hNotEven⟩]
      omega
    · rw [if_neg hSmall] at hHalfPrefix
      rw [if_neg (fun h => hSmall ((hMem t).mpr h.1))]
      omega

private lemma starts_even_mem (j t a : ℕ) :
    a ∈ starts j (2 * t) ↔ 1 ≤ a ∧ a ≤ j ∧ j = t * (2 * a + 2 * t - 1) := by
  simp only [starts, Finset.mem_filter, Finset.mem_Icc, and_assoc, Nat.mul_assoc]
  rw [Nat.mul_left_cancel_iff (by decide : 0 < 2)]

private lemma even_start_conditions (j t a : ℕ) (ht : 0 < t)
    (ha : a ∈ starts j (2 * t)) :
    (2 * t) * (2 * t + 1) ≤ 2 * j ∧ t ∣ j ∧ ¬ (2 * t) ∣ j := by
  obtain ⟨haPos, _, haEq⟩ := (starts_even_mem j t a).mp ha
  refine ⟨?_, ⟨_, haEq⟩, ?_⟩
  · rw [haEq, Nat.mul_assoc]
    gcongr
    omega
  · rintro ⟨b, hb⟩
    have hProd : t * (2 * a + 2 * t - 1) = t * (2 * b) := by
      rw [← haEq, hb]
      ring
    have h := Nat.mul_left_cancel ht hProd
    omega

private lemma starts_even_card (j t : ℕ) (ht : 0 < t) :
    (starts j (2 * t)).card =
      if (2 * t) * (2 * t + 1) ≤ 2 * j ∧ t ∣ j ∧ ¬ (2 * t) ∣ j then 1 else 0 := by
  split_ifs with h
  · obtain ⟨hLeg, ⟨q, hq⟩, hNotDiv⟩ := h
    have hOdd : q % 2 = 1 := by
      by_contra hEven
      apply hNotDiv
      refine ⟨q / 2, ?_⟩
      have hEvenQuotient : q = 2 * (q / 2) := by omega
      calc
        j = t * q := hq
        _ = t * (2 * (q / 2)) := congrArg (t * ·) hEvenQuotient
        _ = (2 * t) * (q / 2) := by ring
    have hBound : 2 * (t * (2 * t + 1)) ≤ 2 * (t * q) := by
      simpa [hq, Nat.mul_assoc] using hLeg
    have hLower : 2 * t + 1 ≤ q :=
      Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hBound (by decide : 0 < 2)) ht
    have hUpper : q ≤ j := by
      calc
        q = 1 * q := by simp
        _ ≤ t * q := Nat.mul_le_mul_right q (by omega)
        _ = j := hq.symm
    let a := (q - (2 * t + 1)) / 2 + 1
    have ha : 2 * a + 2 * t - 1 = q := by
      dsimp [a]
      omega
    apply Finset.card_eq_one_iff_existsUnique.mpr
    refine ⟨a, (starts_even_mem j t a).mpr ⟨?_, ?_, by rw [ha, hq]⟩, ?_⟩
    · dsimp [a]
      omega
    · dsimp [a]
      omega
    · intro b hb
      have hbEq := ((starts_even_mem j t b).mp hb).2.2
      have hbPos := ((starts_even_mem j t b).mp hb).1
      have hProd : t * (2 * b + 2 * t - 1) = t * q := hbEq.symm.trans hq
      have hEq := Nat.mul_left_cancel ht hProd
      omega
  · rw [Finset.card_eq_zero, starts, Finset.filter_eq_empty_iff]
    intro a ha hEq
    exact h (even_start_conditions j t a ht (Finset.mem_filter.mpr ⟨ha, hEq⟩))

private lemma counts_match (j : ℕ) (hj : 0 < j) : evenPartitions j = mirrorPairs j := by
  unfold evenPartitions mirrorPairs
  apply Finset.sum_congr rfl
  intro k hk
  have hkPos : 0 < k := (Finset.mem_Icc.mp hk).1
  by_cases hEven : k % 2 = 0
  · rw [if_pos hEven]
    let t := k / 2
    have hkt : k = 2 * t := by dsimp [t]; omega
    have ht : 0 < t := by omega
    rw [hkt, starts_even_card j t ht, drop_even j t (by omega) ht]
    by_cases hLeg : (2 * t) * (2 * t + 1) ≤ 2 * j <;> simp [hLeg]
  · rw [if_neg hEven, drop_odd j k hkPos hEven]
    split <;> rfl

end OMA.P_oeis_a285902

theorem OMA.solution : type_of% @OMA.S_oeis_a285902.main := by
  intro n _
  apply Finset.sum_congr rfl
  intro j hj
  exact OMA.P_oeis_a285902.counts_match j (Finset.mem_Icc.mp hj).1
