import OMAReductions.R_Erdos101_erdos_101_R5_H2_R6

-- Step Erdos101.erdos_101.R5.H2.R6.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R6
-- Credit: @tarnhold

/-! Greedy conflict-graph independent-set pruning for three maps with fiber cap 3. -/

open EuclideanGeometry
open scoped Classical

private lemma greedy_three_inj (f1 f2 f3 : ℝ² → AffineSubspace ℝ ℝ²) :
    ∀ n : ℕ, ∀ W : Finset ℝ², W.card = n →
      (∀ p ∈ W,
        (W.filter (fun q => f1 q = f1 p)).card ≤ 3 ∧
        (W.filter (fun q => f2 q = f2 p)).card ≤ 3 ∧
        (W.filter (fun q => f3 q = f3 p)).card ≤ 3) →
      ∃ W' : Finset ℝ², W' ⊆ W ∧ W.card ≤ 7 * W'.card ∧
        Set.InjOn f1 (W' : Set ℝ²) ∧
        Set.InjOn f2 (W' : Set ℝ²) ∧
        Set.InjOn f3 (W' : Set ℝ²) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hcard hfib
    by_cases hne : W.Nonempty
    · obtain ⟨p0, hp0W⟩ := hne
      let F1 : Finset ℝ² := (W.filter (fun q => f1 q = f1 p0)).erase p0
      let F2 : Finset ℝ² := (W.filter (fun q => f2 q = f2 p0)).erase p0
      let F3 : Finset ℝ² := (W.filter (fun q => f3 q = f3 p0)).erase p0
      let Conf : Finset ℝ² := W.filter (fun q => f1 q = f1 p0 ∨ f2 q = f2 p0 ∨ f3 q = f3 p0)
      have hp0Conf : p0 ∈ Conf := Finset.mem_filter.mpr ⟨hp0W, Or.inl rfl⟩
      have hConf_sub : Conf ⊆ insert p0 (F1 ∪ (F2 ∪ F3)) := by
        intro q hq
        obtain ⟨hqW, hdisj⟩ := Finset.mem_filter.mp hq
        by_cases hqp : q = p0
        · subst hqp; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          rcases hdisj with h1 | h2 | h3
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨hqW, h1⟩⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨hqW, h2⟩⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨hqW, h3⟩⟩))
      have hF1 : F1.card ≤ 2 := by
        have hmem : p0 ∈ W.filter (fun q => f1 q = f1 p0) := Finset.mem_filter.mpr ⟨hp0W, rfl⟩
        have hadd := Finset.card_erase_add_one hmem
        have hle := (hfib p0 hp0W).1
        change F1.card + 1 = (W.filter (fun q => f1 q = f1 p0)).card at hadd
        omega
      have hF2 : F2.card ≤ 2 := by
        have hmem : p0 ∈ W.filter (fun q => f2 q = f2 p0) := Finset.mem_filter.mpr ⟨hp0W, rfl⟩
        have hadd := Finset.card_erase_add_one hmem
        have hle := (hfib p0 hp0W).2.1
        change F2.card + 1 = (W.filter (fun q => f2 q = f2 p0)).card at hadd
        omega
      have hF3 : F3.card ≤ 2 := by
        have hmem : p0 ∈ W.filter (fun q => f3 q = f3 p0) := Finset.mem_filter.mpr ⟨hp0W, rfl⟩
        have hadd := Finset.card_erase_add_one hmem
        have hle := (hfib p0 hp0W).2.2
        change F3.card + 1 = (W.filter (fun q => f3 q = f3 p0)).card at hadd
        omega
      have hConf_card : Conf.card ≤ 7 := by
        have h1 : Conf.card ≤ (insert p0 (F1 ∪ (F2 ∪ F3))).card := Finset.card_le_card hConf_sub
        have h2 : (insert p0 (F1 ∪ (F2 ∪ F3))).card ≤ (F1 ∪ (F2 ∪ F3)).card + 1 :=
          Finset.card_insert_le _ _
        have h3 : (F1 ∪ (F2 ∪ F3)).card ≤ F1.card + (F2 ∪ F3).card := Finset.card_union_le _ _
        have h4 : (F2 ∪ F3).card ≤ F2.card + F3.card := Finset.card_union_le _ _
        omega
      let W1 : Finset ℝ² := W \ Conf
      have hW1_sub : W1 ⊆ W := Finset.sdiff_subset
      have hW1_lt : W1.card < n := by
        rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hW1_sub, ?_⟩
        intro heq
        have hp0in : p0 ∈ W1 := heq ▸ hp0W
        exact (Finset.mem_sdiff.mp hp0in).2 hp0Conf
      have hfib1 : ∀ p ∈ W1,
          (W1.filter (fun q => f1 q = f1 p)).card ≤ 3 ∧
          (W1.filter (fun q => f2 q = f2 p)).card ≤ 3 ∧
          (W1.filter (fun q => f3 q = f3 p)).card ≤ 3 := by
        intro p hp
        have hpW := hW1_sub hp
        exact ⟨(Finset.card_le_card (Finset.filter_subset_filter _ hW1_sub)).trans (hfib p hpW).1,
          (Finset.card_le_card (Finset.filter_subset_filter _ hW1_sub)).trans (hfib p hpW).2.1,
          (Finset.card_le_card (Finset.filter_subset_filter _ hW1_sub)).trans (hfib p hpW).2.2⟩
      obtain ⟨W1', hW1'sub, hW1'card, hinj1, hinj2, hinj3⟩ :=
        ih W1.card hW1_lt W1 rfl hfib1
      have hp0_not : p0 ∉ W1' := fun h => (Finset.mem_sdiff.mp (hW1'sub h)).2 hp0Conf
      refine ⟨insert p0 W1', Finset.insert_subset hp0W (hW1'sub.trans hW1_sub), ?_, ?_, ?_, ?_⟩
      · have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ W : Conf ⊆ W)
        change W1.card + Conf.card = W.card at hsplit
        rw [Finset.card_insert_of_notMem hp0_not]
        omega
      · intro a ha b hb heq
        rcases Finset.mem_insert.mp ha with rfl | ha1 <;> rcases Finset.mem_insert.mp hb with rfl | hb1
        · rfl
        · exfalso
          exact (Finset.mem_sdiff.mp (hW1'sub hb1)).2
            (Finset.mem_filter.mpr ⟨hW1_sub (hW1'sub hb1), Or.inl heq.symm⟩)
        · exfalso
          exact (Finset.mem_sdiff.mp (hW1'sub ha1)).2
            (Finset.mem_filter.mpr ⟨hW1_sub (hW1'sub ha1), Or.inl heq⟩)
        · exact hinj1 ha1 hb1 heq
      · intro a ha b hb heq
        rcases Finset.mem_insert.mp ha with rfl | ha1 <;> rcases Finset.mem_insert.mp hb with rfl | hb1
        · rfl
        · exfalso
          exact (Finset.mem_sdiff.mp (hW1'sub hb1)).2
            (Finset.mem_filter.mpr ⟨hW1_sub (hW1'sub hb1), Or.inr (Or.inl heq.symm)⟩)
        · exfalso
          exact (Finset.mem_sdiff.mp (hW1'sub ha1)).2
            (Finset.mem_filter.mpr ⟨hW1_sub (hW1'sub ha1), Or.inr (Or.inl heq)⟩)
        · exact hinj2 ha1 hb1 heq
      · intro a ha b hb heq
        rcases Finset.mem_insert.mp ha with rfl | ha1 <;> rcases Finset.mem_insert.mp hb with rfl | hb1
        · rfl
        · exfalso
          exact (Finset.mem_sdiff.mp (hW1'sub hb1)).2
            (Finset.mem_filter.mpr ⟨hW1_sub (hW1'sub hb1), Or.inr (Or.inr heq.symm)⟩)
        · exfalso
          exact (Finset.mem_sdiff.mp (hW1'sub ha1)).2
            (Finset.mem_filter.mpr ⟨hW1_sub (hW1'sub ha1), Or.inr (Or.inr heq)⟩)
        · exact hinj3 ha1 hb1 heq
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp, by simp, by simp⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R6.H1 := by
  intro W f1 f2 f3 hfib
  exact greedy_three_inj f1 f2 f3 W.card W rfl hfib
