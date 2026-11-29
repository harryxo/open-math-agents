import OMAStatements.S_oeis_a212814
import Mathlib

namespace OMA.P_oeis_a212814

open OMA.S_oeis_a212814

private lemma prime_list_eq_nil {xs : List ℕ} (hsum : xs.sum = 0)
    (hprime : ∀ p ∈ xs, Nat.Prime p) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons p rest =>
      have hp := (hprime p (by simp)).pos
      simp only [List.sum_cons] at hsum
      omega

private lemma length_le_sum {xs : List ℕ} (hprime : ∀ p ∈ xs, Nat.Prime p) :
    xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons p rest ih =>
      have hp := (hprime p (by simp)).two_le
      have hrest := ih fun q hq => hprime q (List.mem_cons_of_mem _ hq)
      simp only [List.length_cons, List.sum_cons]
      omega

private lemma mem_primeLists (fuel w low : ℕ) (xs : List ℕ) :
    xs ∈ primeLists fuel w low ↔
      xs.length ≤ fuel ∧ xs.sum = w ∧ xs.Pairwise (· ≤ ·) ∧
        ∀ p ∈ xs, low ≤ p ∧ Nat.Prime p := by
  induction fuel generalizing w low xs with
  | zero =>
      cases xs <;> by_cases hw : w = 0 <;> simp [primeLists, hw, eq_comm]
  | succ fuel ih =>
      by_cases hw : w = 0
      · subst w
        rw [primeLists, if_pos rfl]
        constructor
        · intro h
          have hnil : xs = [] := by simpa using h
          subst xs
          simp
        · rintro ⟨_, hsum, _, hparts⟩
          have hnil := prime_list_eq_nil hsum (fun p hp => (hparts p hp).2)
          simp [hnil]
      · simp only [primeLists, if_neg hw, List.mem_flatMap]
        constructor
        · rintro ⟨p, hpRange, hpMem⟩
          by_cases hp : low ≤ p ∧ Nat.Prime p
          · rw [if_pos hp] at hpMem
            obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp hpMem
            obtain ⟨hLen, hSum, hSort, hParts⟩ := (ih (w - p) p rest).mp hrest
            refine ⟨by simpa using Nat.succ_le_succ hLen, ?_,
              List.pairwise_cons.mpr ⟨fun q hq => (hParts q hq).1, hSort⟩, ?_⟩
            · have hBound := List.mem_range.mp hpRange
              simp only [List.sum_cons]
              omega
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · exact hp
              · exact ⟨hp.1.trans (hParts q hq).1, (hParts q hq).2⟩
          · simp [hp] at hpMem
        · rintro ⟨hLen, hSum, hSort, hParts⟩
          cases xs with
          | nil =>
              simp at hSum
              exact (hw hSum.symm).elim
          | cons p rest =>
              have hp := hParts p (by simp)
              have hSorted := List.pairwise_cons.mp hSort
              simp only [List.length_cons, List.sum_cons] at hLen hSum
              refine ⟨p, List.mem_range.mpr (by omega), ?_⟩
              rw [if_pos hp]
              refine List.mem_map.mpr ⟨rest, (ih (w - p) p rest).mpr ?_, rfl⟩
              refine ⟨by omega, by omega, hSorted.2, ?_⟩
              intro q hq
              exact ⟨hSorted.1 q hq, (hParts q (List.mem_cons_of_mem _ hq)).2⟩

private lemma mem_primePartitions (w : ℕ) (xs : List ℕ) :
    xs ∈ primePartitions w ↔
      xs.sum = w ∧ xs.Pairwise (· ≤ ·) ∧ ∀ p ∈ xs, Nat.Prime p := by
  rw [primePartitions, List.mem_toFinset, mem_primeLists]
  constructor
  · rintro ⟨_, hsum, hsorted, hparts⟩
    exact ⟨hsum, hsorted, fun p hp => (hparts p hp).2⟩
  · rintro ⟨hsum, hsorted, hprime⟩
    exact ⟨hsum ▸ length_le_sum hprime, hsum, hsorted,
      fun p hp => ⟨(hprime p hp).two_le, hprime p hp⟩⟩

private lemma factors_of_partition {w : ℕ} {xs : List ℕ} (hx : xs ∈ primePartitions w) :
    xs = xs.prod.primeFactorsList := by
  obtain ⟨_, hsorted, hprime⟩ := (mem_primePartitions w xs).mp hx
  exact (Nat.primeFactorsList_unique rfl hprime).eq_of_sortedLE
    hsorted.sortedLE (Nat.primeFactorsList_sorted _)

private def predecessors (y : ℕ) : Finset ℕ := (primePartitions (y - 1)).image List.prod

private lemma mem_predecessors {n y : ℕ} (hy : 0 < y) :
    n ∈ predecessors y ↔ n ≠ 0 ∧ advance n = y := by
  unfold predecessors
  constructor
  · rintro h
    obtain ⟨xs, hx, rfl⟩ := Finset.mem_image.mp h
    have hsum := ((mem_primePartitions (y - 1) xs).mp hx).1
    have hprime := ((mem_primePartitions (y - 1) xs).mp hx).2.2
    refine ⟨?_, ?_⟩
    · intro h
      exact (hprime 0 (List.prod_eq_zero_iff.mp h)).ne_zero rfl
    · unfold advance
      rw [← factors_of_partition hx, hsum]
      omega
  · rintro ⟨hn, hAdvance⟩
    refine Finset.mem_image.mpr ⟨n.primeFactorsList, ?_, Nat.prod_primeFactorsList hn⟩
    refine (mem_primePartitions (y - 1) _).mpr ⟨?_, (Nat.primeFactorsList_sorted n).pairwise, ?_⟩
    · unfold advance at hAdvance
      omega
    · intro p hp
      exact Nat.prime_of_mem_primeFactorsList hp

private lemma card_predecessors (y : ℕ) :
    (predecessors y).card = (primePartitions (y - 1)).card := by
  apply Finset.card_image_of_injOn
  intro xs hx ys hy heq
  exact (factors_of_partition hx).trans (heq ▸ (factors_of_partition hy).symm)

private def nextLayer (ys : Finset ℕ) : Finset ℕ :=
  (ys.biUnion predecessors).filter fun n => 7 ≤ n ∧ n ≠ 8

private lemma mem_nextLayer {ys : Finset ℕ} (hy : ∀ y ∈ ys, 0 < y) (n : ℕ) :
    n ∈ nextLayer ys ↔ 7 ≤ n ∧ n ≠ 8 ∧ advance n ∈ ys := by
  simp only [nextLayer, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨y, hyMem, hn⟩, hnBound, hnEight⟩
    have hEq := ((mem_predecessors (hy y hyMem)).mp hn).2
    exact ⟨hnBound, hnEight, hEq.symm ▸ hyMem⟩
  · rintro ⟨hnBound, hnEight, hnMem⟩
    exact ⟨⟨advance n, hnMem, (mem_predecessors (hy _ hnMem)).mpr ⟨by omega, rfl⟩⟩,
      hnBound, hnEight⟩

private lemma first_one : {n : ℕ | firstArrival 1 n} = (oneStep : Set ℕ) := by
  have hCalc : nextLayer {8} = oneStep := by decide +kernel
  ext n
  change (7 ≤ n ∧ n ≠ 8 ∧ advance n = 8) ↔ n ∈ oneStep
  rw [← hCalc, mem_nextLayer (by simp) n]
  simp

private lemma first_two : {n : ℕ | firstArrival 2 n} = (twoSteps : Set ℕ) := by
  have hCalc : nextLayer oneStep = twoSteps := by decide +kernel
  have hPos : ∀ y ∈ oneStep, 0 < y := by decide
  ext n
  change (7 ≤ n ∧ n ≠ 8 ∧ firstArrival 1 (advance n)) ↔ n ∈ twoSteps
  rw [← hCalc, mem_nextLayer hPos]
  exact and_congr_right fun _ => and_congr_right fun _ => Set.ext_iff.mp first_one _

private lemma twoSteps_ge (y : ℕ) (hy : y ∈ twoSteps) : 9 ≤ y := by
  have h : ∀ y ∈ twoSteps, 9 ≤ y := by decide
  exact h y hy

private lemma small_advance (n : ℕ) (hn : n < 7) : advance n < 7 := by
  interval_cases n <;> decide +kernel

private lemma first_three :
    {n : ℕ | firstArrival 3 n} = ((twoSteps.biUnion predecessors : Finset ℕ) : Set ℕ) := by
  ext n
  show (7 ≤ n ∧ n ≠ 8 ∧ firstArrival 2 (advance n)) ↔ n ∈ twoSteps.biUnion predecessors
  have hTwo : firstArrival 2 (advance n) ↔ advance n ∈ twoSteps :=
    Set.ext_iff.mp first_two _
  rw [hTwo, Finset.mem_biUnion]
  constructor
  · rintro ⟨hn, _, hMem⟩
    exact ⟨advance n, hMem,
      (mem_predecessors (by have := twoSteps_ge _ hMem; omega)).mpr ⟨by omega, rfl⟩⟩
  · rintro ⟨y, hy, hn⟩
    have hBound := twoSteps_ge y hy
    have hEq := ((mem_predecessors (by omega)).mp hn).2
    have hnLarge : 7 ≤ n := by
      by_contra! hnSmall
      have := small_advance n hnSmall
      omega
    have hnEight : n ≠ 8 := by
      intro heq
      subst n
      have hEight : advance 8 = 7 := by decide +kernel
      omega
    exact ⟨hnLarge, hnEight, hEq.symm ▸ hy⟩

private lemma third_count :
    ({n : ℕ | firstArrival 3 n}).ncard = ∑ y ∈ twoSteps, (primePartitions (y - 1)).card := by
  have hDisjoint : (twoSteps : Set ℕ).PairwiseDisjoint predecessors := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    have haBound := twoSteps_ge a ha
    have hbBound := twoSteps_ge b hb
    have haEq := ((mem_predecessors (by omega)).mp hnA).2
    have hbEq := ((mem_predecessors (by omega)).mp hnB).2
    exact hab (haEq.symm.trans hbEq)
  rw [first_three, Set.ncard_coe_finset, Finset.card_biUnion hDisjoint]
  exact Finset.sum_congr rfl fun y _ => card_predecessors y

private lemma primeLists_nodup (fuel w low : ℕ) : (primeLists fuel w low).Nodup := by
  induction fuel generalizing w low with
  | zero =>
      by_cases hw : w = 0 <;> simp [primeLists, hw]
  | succ fuel ih =>
      by_cases hw : w = 0
      · simp [primeLists, hw]
      · rw [primeLists, if_neg hw, List.nodup_flatMap]
        constructor
        · intro p _
          split
          · exact (ih _ _).map fun _ _ h => (List.cons.inj h).2
          · exact List.nodup_nil
        · refine (List.nodup_range).imp ?_
          intro p q hne xs hp hq
          simp only [Function.onFun] at hp hq
          by_cases hpPrime : low ≤ p ∧ Nat.Prime p
          · by_cases hqPrime : low ≤ q ∧ Nat.Prime q
            · rw [if_pos hpPrime] at hp
              rw [if_pos hqPrime] at hq
              obtain ⟨rest, _, rfl⟩ := List.mem_map.mp hp
              obtain ⟨rest', _, heq⟩ := List.mem_map.mp hq
              exact hne (List.cons.inj heq).1.symm
            · simp [hqPrime] at hq
          · simp [hpPrime] at hp

private def countPrimeLists : ℕ → ℕ → ℕ → ℕ
  | 0, w, _ => if w = 0 then 1 else 0
  | fuel + 1, w, low =>
    if w = 0 then 1 else
      ((List.range (w + 1)).map fun p =>
        if low ≤ p ∧ Nat.Prime p then countPrimeLists fuel (w - p) p else 0).sum

private lemma length_primeLists (fuel w low : ℕ) :
    (primeLists fuel w low).length = countPrimeLists fuel w low := by
  induction fuel generalizing w low with
  | zero =>
      by_cases hw : w = 0 <;> simp [primeLists, countPrimeLists, hw]
  | succ fuel ih =>
      by_cases hw : w = 0
      · simp [primeLists, countPrimeLists, hw]
      · rw [primeLists, countPrimeLists, if_neg hw, if_neg hw, List.length_flatMap]
        congr 1
        apply List.map_congr_left
        intro p _
        split <;> simp [*, ih]

private lemma partition_card (w : ℕ) : (primePartitions w).card = countPrimeLists w w 2 := by
  unfold primePartitions
  rw [List.toFinset_card_of_nodup (primeLists_nodup w w 2), length_primeLists]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma partition_total :
    (∑ n ∈ twoSteps, (primePartitions (n - 1)).card) = 2632 := by
  simp only [partition_card]
  decide +kernel

end OMA.P_oeis_a212814

theorem OMA.solution : type_of% @OMA.S_oeis_a212814.main := by
  exact ⟨OMA.P_oeis_a212814.first_one, OMA.P_oeis_a212814.first_two,
    OMA.P_oeis_a212814.third_count, OMA.P_oeis_a212814.partition_total, by decide +kernel⟩
