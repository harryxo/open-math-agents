import OMAStatements.S_mo_383872
import Mathlib

namespace OMA.P_mo_383872

open Finset

theorem cond (n : ℕ) (k : ℕ → ℕ) (hpos : ∀ i < n, 0 < k i)
    (hmono : ∀ i j, i ≤ j → j < n → k i ≤ k j)
    (h1 : ∀ m : ℕ, m ≤ ∑ i ∈ Finset.range n, k i →
        ∃ T ⊆ Finset.range n, ∑ i ∈ T, k i = m) :
    ∀ j < n, k j ≤ (∑ i ∈ range j, k i) + 1 := by
  intro j hj
  by_contra hlt
  push Not at hlt
  have hS : (∑ i ∈ range j, k i) + k j ≤ ∑ i ∈ range n, k i := by
    rw [← sum_range_succ]
    apply sum_le_sum_of_subset
    intro x hx
    simp only [mem_range] at hx ⊢
    omega
  obtain ⟨T, hT, hTs⟩ := h1 ((∑ i ∈ range j, k i) + 1) (by omega)
  by_cases hex : ∃ i ∈ T, j ≤ i
  · obtain ⟨i, hiT, hji⟩ := hex
    have hin : i < n := mem_range.mp (hT hiT)
    have h1 : k i ≤ ∑ i ∈ T, k i := single_le_sum (fun _ _ => Nat.zero_le _) hiT
    have h2 := hmono j i hji hin
    omega
  · push Not at hex
    have hsub : T ⊆ range j := fun i hi => mem_range.mpr (hex i hi)
    have := sum_le_sum_of_subset (f := k) hsub
    omega

theorem part (k : ℕ → ℕ) : ∀ j : ℕ, (∀ i < j, k i ≤ (∑ l ∈ range i, k l) + 1) →
    ∀ A : Finset ℤ, A.card = ∑ i ∈ Finset.range j, k i →
        ∃ f : ℤ → ℕ, (∀ x ∈ A, f x < j) ∧ ∀ i < j,
          (A.filter (fun x => f x = i)).card = k i ∧
          ((k i : ℕ) : ℤ) ∣ ∑ x ∈ A.filter (fun x => f x = i), x := by
  intro j
  induction j with
  | zero =>
    intro _ A hA
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro x hx
      simp at hA
      simp [hA] at hx
    · intro i hi
      omega
  | succ j ih =>
    intro hc A hA
    rw [sum_range_succ] at hA
    have hcj := hc j (by omega)
    obtain ⟨t, htA, htc, htd⟩ :=
      Int.erdos_ginzburg_ziv (s := A) (n := k j) (fun x : ℤ => x) (by omega)
    have hcard : (A \ t).card = ∑ i ∈ range j, k i := by
      have := card_sdiff_add_card_eq_card htA
      omega
    obtain ⟨f', hf'1, hf'2⟩ := ih (fun i hi => hc i (by omega)) (A \ t) hcard
    refine ⟨fun x => if x ∈ t then j else f' x, ?_, ?_⟩
    · intro x hx
      by_cases hxt : x ∈ t
      · simp [hxt]
      · simp only [hxt, if_false]
        have := hf'1 x (mem_sdiff.mpr ⟨hx, hxt⟩)
        omega
    · intro i hi
      by_cases hij : i = j
      · subst hij
        have heq : A.filter (fun x => (if x ∈ t then i else f' x) = i) = t := by
          ext x
          simp only [mem_filter]
          constructor
          · rintro ⟨hxA, hx⟩
            by_contra hxt
            simp only [hxt, if_false] at hx
            have := hf'1 x (mem_sdiff.mpr ⟨hxA, hxt⟩)
            omega
          · intro hxt
            exact ⟨htA hxt, by simp [hxt]⟩
        rw [heq]
        exact ⟨htc, htd⟩
      · have hij' : i < j := by omega
        have heq : A.filter (fun x => (if x ∈ t then j else f' x) = i) =
            (A \ t).filter (fun x => f' x = i) := by
          ext x
          simp only [mem_filter, mem_sdiff]
          constructor
          · rintro ⟨hxA, hx⟩
            by_cases hxt : x ∈ t
            · simp only [hxt, if_true] at hx
              omega
            · simp only [hxt, if_false] at hx
              exact ⟨⟨hxA, hxt⟩, hx⟩
          · rintro ⟨⟨hxA, hxt⟩, hx⟩
            exact ⟨hxA, by simp [hxt, hx]⟩
        rw [heq]
        exact hf'2 i hij'

theorem dvd_cases (a c : ℕ) (h : a ∣ c) (hc : c ≤ a) : c = 0 ∨ c = a := by
  obtain ⟨q, rfl⟩ := h
  rcases Nat.eq_zero_or_pos a with ha | ha
  · left; simp [ha]
  · rcases Nat.lt_or_ge q 2 with hq | hq
    · interval_cases q <;> simp
    · nlinarith

theorem converse (n : ℕ) (k : ℕ → ℕ) (hpos : ∀ i < n, 0 < k i)
    (h2 : ∀ A : Finset ℤ, A.card = ∑ i ∈ Finset.range n, k i →
        ∃ f : ℤ → ℕ, (∀ x ∈ A, f x < n) ∧ ∀ i < n,
          (A.filter (fun x => f x = i)).card = k i ∧
          ((k i : ℕ) : ℤ) ∣ ∑ x ∈ A.filter (fun x => f x = i), x) :
    ∀ m : ℕ, m ≤ ∑ i ∈ Finset.range n, k i →
        ∃ T ⊆ Finset.range n, ∑ i ∈ T, k i = m := by
  intro m hm
  set S := ∑ i ∈ Finset.range n, k i with hSdef
  set P : ℕ := ∏ i ∈ range n, k i with hPdef
  have hPpos : 0 < P := prod_pos (fun i hi => hpos i (mem_range.mp hi))
  have hPdvd : ∀ i < n, k i ∣ P := fun i hi => dvd_prod_of_mem k (mem_range.mpr hi)
  set ones : Finset ℤ := (range m).image (fun t : ℕ => 2 * (P : ℤ) * t + 1) with hones
  set zeros : Finset ℤ := (range (S - m)).image (fun t : ℕ => 2 * (P : ℤ) * t) with hzeros
  have hPz : (2 * (P : ℤ)) ≠ 0 := by positivity
  have hdisj : Disjoint ones zeros := by
    rw [disjoint_left]
    intro x hx1 hx0
    simp only [hones, hzeros, mem_image, mem_range] at hx1 hx0
    obtain ⟨a, _, rfl⟩ := hx1
    obtain ⟨b, _, hb⟩ := hx0
    have h' : 2 * ((P : ℤ) * b) = 2 * ((P : ℤ) * a) + 1 := by linarith
    generalize (P : ℤ) * b = u at h'
    generalize (P : ℤ) * a = v at h'
    omega
  have hcones : ones.card = m := by
    rw [hones, card_image_of_injective]
    · simp
    · intro a b hab
      simp only at hab
      have : 2 * (P : ℤ) * a = 2 * (P : ℤ) * b := by linarith
      have := mul_left_cancel₀ hPz this
      exact_mod_cast this
  have hczeros : zeros.card = S - m := by
    rw [hzeros, card_image_of_injective]
    · simp
    · intro a b hab
      simp only at hab
      have := mul_left_cancel₀ hPz hab
      exact_mod_cast this
  set A := ones ∪ zeros with hA
  have hAcard : A.card = S := by
    rw [hA, card_union_of_disjoint hdisj, hcones, hczeros]
    omega
  obtain ⟨f, hf1, hf2⟩ := h2 A hAcard
  have honesA : ones ⊆ A := subset_union_left
  have key : ∀ i < n, ∀ x ∈ A, ((k i : ℕ) : ℤ) ∣ x - (if x ∈ ones then 1 else 0) := by
    intro i hi x hx
    have hkP : ((k i : ℕ) : ℤ) ∣ 2 * (P : ℤ) :=
      Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (hPdvd i hi)) 2
    by_cases hxo : x ∈ ones
    · rw [if_pos hxo]
      have hxo' := hxo
      simp only [hones, mem_image, mem_range] at hxo'
      obtain ⟨a, _, rfl⟩ := hxo'
      simp only [add_sub_cancel_right]
      exact Dvd.dvd.mul_right hkP _
    · rw [if_neg hxo]
      have hxz : x ∈ zeros := by
        rcases mem_union.mp hx with h | h
        · exact absurd h hxo
        · exact h
      simp only [hzeros, mem_image, mem_range] at hxz
      obtain ⟨b, _, rfl⟩ := hxz
      simp only [sub_zero]
      exact Dvd.dvd.mul_right hkP _
  set c : ℕ → ℕ := fun i => ((A.filter (fun x => f x = i)).filter (fun x => x ∈ ones)).card
    with hc
  have hcdvd : ∀ i < n, k i ∣ c i := by
    intro i hi
    obtain ⟨hcard, hdvd⟩ := hf2 i hi
    have h3 : ((k i : ℕ) : ℤ) ∣ ∑ x ∈ A.filter (fun x => f x = i),
        (x - (if x ∈ ones then 1 else 0)) :=
      dvd_sum (fun x hx => key i hi x (mem_filter.mp hx).1)
    rw [sum_sub_distrib, sum_boole] at h3
    have h4 := dvd_sub hdvd h3
    simp only [sub_sub_cancel] at h4
    exact_mod_cast h4
  have hcle : ∀ i < n, c i ≤ k i := by
    intro i hi
    have := card_filter_le (A.filter (fun x => f x = i)) (fun x => x ∈ ones)
    rw [(hf2 i hi).1] at this
    exact this
  have hcases : ∀ i < n, c i = 0 ∨ c i = k i := fun i hi => dvd_cases _ _ (hcdvd i hi) (hcle i hi)
  refine ⟨(range n).filter (fun i => c i = k i), filter_subset _ _, ?_⟩
  rw [sum_filter]
  have hsumc : ∑ i ∈ range n, (if c i = k i then k i else 0) = ∑ i ∈ range n, c i := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rcases hcases i hi' with h | h
    · by_cases hk : c i = k i
      · rw [if_pos hk, hk]
      · rw [if_neg hk, h]
    · rw [if_pos h, h]
  rw [hsumc]
  have hfib := card_eq_sum_card_fiberwise (f := f) (s := ones) (t := range n)
    (fun x hx => mem_range.mpr (hf1 x (honesA hx)))
  rw [hcones] at hfib
  rw [hfib]
  apply sum_congr rfl
  intro i _
  simp only [hc]
  congr 1
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨_, hfx⟩, hx⟩
    exact ⟨hx, hfx⟩
  · rintro ⟨hx, hfx⟩
    exact ⟨⟨honesA hx, hfx⟩, hx⟩

end OMA.P_mo_383872

theorem OMA.solution : type_of% @OMA.S_mo_383872.main := by
  intro n k hpos hmono
  constructor
  · intro h1 A hA
    exact OMA.P_mo_383872.part k n (OMA.P_mo_383872.cond n k hpos hmono h1) A hA
  · intro h2
    exact OMA.P_mo_383872.converse n k hpos h2
