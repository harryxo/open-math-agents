import OMAStatements.S_mo_112058
import Mathlib

namespace OMA.P_mo_112058

open OMA.S_mo_112058

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

private theorem live_part_card (A S : Finset V) :
    ((Finset.univ : Finset {v : V // v ∉ S}).filter (fun v => v.val ∈ A)).card =
      (A \ S).card := by
  classical
  let e : {v : V // v ∉ S} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← Finset.card_map e]
  congr 1
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, he⟩ := Finset.mem_map.mp hv
    change w.val = v at he
    subst v
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).2, w.property⟩
  · intro hv
    obtain ⟨ha, hs⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_map.mpr ⟨⟨v, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩

private theorem upper (G : SimpleGraph V) (A S : Finset V)
    (cross : ∀ ⦃v w⦄, G.Adj v w → (v ∈ A ↔ w ∉ A)) :
    oddComponents G S - S.card ≤
      ((Finset.univ \ A).card : ℤ) - A.card + 2 * deficiencyA G A := by
  classical
  let B := Finset.univ \ A
  let W := {v : V // v ∉ S}
  let H : SimpleGraph W := remaining G S
  let C := H.ConnectedComponent
  letI : Fintype C := Fintype.ofFinite C
  let q : W → C := H.connectedComponentMk
  let Ap : Finset W := Finset.univ.filter fun v => v.val ∈ A
  let Bp : Finset W := Finset.univ.filter fun v => v.val ∈ B
  let aCount : C → ℕ := fun c => (Ap.filter fun v => q v = c).card
  let bCount : C → ℕ := fun c => (Bp.filter fun v => q v = c).card
  let delta : C → ℤ := fun c => (aCount c : ℤ) - bCount c
  let positive : Finset C := Finset.univ.filter fun c => 0 < delta c
  let ApPos := Ap.filter fun v => q v ∈ positive
  let BpPos := Bp.filter fun v => q v ∈ positive
  let e : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let T := ApPos.map e
  let U := BpPos.map e
  have hTA : T ⊆ A := by
    intro v hv
    obtain ⟨w, hw, he⟩ := Finset.mem_map.mp hv
    change w.val = v at he
    subst v
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
  -- The neighbors of T outside S are in the same A-heavy components.
  have hNeighbors : neighbors G T ⊆ U ∪ (S ∩ B) := by
    intro v hv
    obtain ⟨x, hx, hxv⟩ : ∃ x ∈ T, G.Adj x v := by
      simpa [neighbors] using hv
    have hvB : v ∈ B := by simpa [B] using (cross hxv).mp (hTA hx)
    obtain ⟨w, hw, he⟩ := Finset.mem_map.mp hx
    change w.val = x at he
    subst x
    by_cases hs : v ∈ S
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hs, hvB⟩)
    · let z : W := ⟨v, hs⟩
      have hadj : H.Adj w z := hxv
      have hq : q w = q z := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
      have hz : q z ∈ positive := hq ▸ (Finset.mem_filter.mp hw).2
      apply Finset.mem_union_left
      exact Finset.mem_map.mpr ⟨z,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩, hz⟩, rfl⟩
  have hMax : (T.card : ℤ) - (neighbors G T).card ≤ deficiencyA G A :=
    Finset.le_sup' (fun X => (X.card : ℤ) - (neighbors G X).card)
      (Finset.mem_powerset.mpr hTA)
  have hN := (Finset.card_le_card hNeighbors).trans (Finset.card_union_le U (S ∩ B))
  have hAP : (∑ c ∈ positive, (aCount c : ℤ)) = T.card := by
    exact_mod_cast
      (show ∑ c ∈ positive, aCount c = T.card by
        rw [Finset.card_map]
        exact Finset.sum_card_fiberwise_eq_card_filter Ap positive q)
  have hBP : (∑ c ∈ positive, (bCount c : ℤ)) = U.card := by
    exact_mod_cast
      (show ∑ c ∈ positive, bCount c = U.card by
        rw [Finset.card_map]
        exact Finset.sum_card_fiberwise_eq_card_filter Bp positive q)
  have hposSum : (∑ c : C, if c ∈ positive then delta c else 0) =
      (T.card : ℤ) - U.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp only [delta, Finset.sum_sub_distrib, hAP, hBP]
  have hASum : (∑ c : C, (aCount c : ℤ)) = (A \ S).card := by
    exact_mod_cast
      (show ∑ c : C, aCount c = (A \ S).card by
        refine (Finset.card_eq_sum_card_fiberwise (f := q) (s := Ap)
          (t := Finset.univ) (by intro v _; exact Finset.mem_univ (q v))).symm.trans ?_
        exact live_part_card A S)
  have hBSum : (∑ c : C, (bCount c : ℤ)) = (B \ S).card := by
    exact_mod_cast
      (show ∑ c : C, bCount c = (B \ S).card by
        refine (Finset.card_eq_sum_card_fiberwise (f := q) (s := Bp)
          (t := Finset.univ) (by intro v _; exact Finset.mem_univ (q v))).symm.trans ?_
        exact live_part_card B S)
  have hDeltaSum : (∑ c : C, delta c) = ((A \ S).card : ℤ) - (B \ S).card := by
    simp only [delta, Finset.sum_sub_distrib, hASum, hBSum]
  have hsplit (c : C) :
      aCount c + bCount c = (Finset.univ.filter fun v => q v = c).card := by
    have hA : Ap.filter (fun v => q v = c) =
        (Finset.univ.filter fun v => q v = c).filter (fun v => v.val ∈ A) := by
      ext v
      simp [Ap, and_comm]
    have hB : Bp.filter (fun v => q v = c) =
        (Finset.univ.filter fun v => q v = c).filter (fun v => v.val ∉ A) := by
      ext v
      simp [Bp, B, and_comm]
    simp only [aCount, bCount, hA, hB, Finset.card_filter_add_card_filter_not]
  -- An odd component has nonzero imbalance, so it contributes at most its absolute imbalance.
  have hpoint (c : C) :
      (if Odd ((Finset.univ.filter fun v => q v = c).card) then (1 : ℤ) else 0) ≤
        2 * (if c ∈ positive then delta c else 0) - delta c := by
    have hp : c ∈ positive ↔ 0 < delta c := by simp [positive]
    by_cases hc : c ∈ positive
    · have hd := hp.mp hc
      rw [if_pos hc]
      split <;> omega
    · have hd : delta c ≤ 0 := le_of_not_gt (fun h => hc (hp.mpr h))
      rw [if_neg hc]
      split
      · rename_i ho
        obtain ⟨k, hk⟩ := ho
        have hs := hsplit c
        dsimp only [delta] at hd ⊢
        omega
      · omega
  have hOdd := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hpoint c)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hposSum, hDeltaSum] at hOdd
  change oddComponents G S ≤ _ at hOdd
  have hA := Finset.card_sdiff_add_card_inter A S
  have hB := Finset.card_sdiff_add_card_inter B S
  have hS : (S ∩ A).card + (S ∩ B).card = S.card := by
    have heA : S ∩ A = S.filter (fun v => v ∈ A) := by ext v; simp
    have heB : S ∩ B = S.filter (fun v => v ∉ A) := by ext v; simp [B]
    rw [heA, heB, Finset.card_filter_add_card_filter_not]
  rw [Finset.inter_comm A S] at hA
  rw [Finset.inter_comm B S] at hB
  change oddComponents G S - S.card ≤ (B.card : ℤ) - A.card + 2 * deficiencyA G A
  omega

private theorem oddComponents_without_edges (G : SimpleGraph V) (S : Finset V)
    (h : remaining G S = ⊥) : oddComponents G S = ((Finset.univ \ S).card : ℤ) := by
  classical
  let W := {v : V // v ∉ S}
  let H : SimpleGraph W := remaining G S
  letI := Fintype.ofFinite H.ConnectedComponent
  let q := H.connectedComponentMk
  have hinj : Function.Injective q := by
    intro x y he
    have hr : (remaining G S).Reachable x y := SimpleGraph.ConnectedComponent.exact he
    simpa [h, SimpleGraph.reachable_bot] using hr
  have hsurj : Function.Surjective q := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => exact ⟨v, rfl⟩
  have hOne (c : H.ConnectedComponent) : (Finset.univ.filter fun v => q v = c).card = 1 := by
    obtain ⟨v, rfl⟩ := hsurj c
    have e : (Finset.univ.filter fun w => q w = q v) = {v} := by
      ext w
      simp [hinj.eq_iff]
    simp [e]
  have hW : Fintype.card W = (Finset.univ \ S).card := by
    change Fintype.card {v : V // v ∉ S} = _
    rw [Fintype.card_subtype, Finset.filter_notMem_eq_sdiff]
  have hC : Fintype.card H.ConnectedComponent = (Finset.univ \ S).card :=
    (Fintype.card_congr (Equiv.ofBijective q ⟨hinj, hsurj⟩)).symm.trans hW
  change (∑ c : H.ConnectedComponent,
    if Odd ((Finset.univ.filter fun v => q v = c).card) then (1 : ℤ) else 0) = _
  simp [hOne, hC]

private theorem lower (G : SimpleGraph V) (A X : Finset V)
    (cross : ∀ ⦃v w⦄, G.Adj v w → (v ∈ A ↔ w ∉ A)) (hXA : X ⊆ A) :
    ((Finset.univ \ A).card : ℤ) - A.card +
      2 * ((X.card : ℤ) - (neighbors G X).card) ≤ deficiency G := by
  classical
  let N := neighbors G X
  let S := (A \ X) ∪ N
  have hdisj : Disjoint (A \ X) N := by
    refine Finset.disjoint_left.mpr (fun v hv hvN => ?_)
    obtain ⟨x, hx, hxv⟩ : ∃ x ∈ X, G.Adj x v := by
      simpa [N, neighbors] using hvN
    exact (cross hxv).mp (hXA hx) (Finset.mem_sdiff.mp hv).1
  -- Deleting these vertices removes all edges.
  have blocked {v w : V} (hv : v ∉ S) (hw : w ∉ S) (hvw : G.Adj v w) (hvA : v ∈ A) :
      False := by
    have hvX : v ∈ X := by
      by_contra hx
      exact hv (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvA, hx⟩))
    have hwN : w ∈ N := by
      simpa [N, neighbors] using (show ∃ x ∈ X, G.Adj x w from ⟨v, hvX, hvw⟩)
    exact hw (Finset.mem_union_right _ hwN)
  have hEmpty : remaining G S = ⊥ := by
    ext v w
    constructor
    · intro h
      change G.Adj v.val w.val at h
      by_cases hv : v.val ∈ A
      · exact (blocked v.property w.property h hv).elim
      · exact (blocked w.property v.property h.symm ((cross h.symm).mpr hv)).elim
    · simp
  have hs := Finset.card_union_of_disjoint hdisj
  change S.card = (A \ X).card + N.card at hs
  have hx := Finset.card_sdiff_add_card_eq_card hXA
  have hA := Finset.card_add_card_compl A
  have hS := Finset.card_add_card_compl S
  have hOdd := oddComponents_without_edges G S hEmpty
  have hMax : oddComponents G S - S.card ≤ deficiency G :=
    Finset.le_sup' (fun R => oddComponents G R - R.card)
      (Finset.mem_powerset.mpr (Finset.subset_univ S))
  change ((Finset.univ \ A).card : ℤ) - A.card + 2 * ((X.card : ℤ) - N.card) ≤ deficiency G
  change A.card + (Finset.univ \ A).card = Fintype.card V at hA
  change S.card + (Finset.univ \ S).card = Fintype.card V at hS
  omega

theorem identity (G : SimpleGraph V) (A : Finset V)
    (cross : ∀ ⦃v w⦄, G.Adj v w → (v ∈ A ↔ w ∉ A)) :
    deficiency G = ((Finset.univ \ A).card : ℤ) - A.card + 2 * deficiencyA G A := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun S _ => upper G A S cross
  · obtain ⟨X, hX, hmax⟩ := Finset.exists_mem_eq_sup'
      (show A.powerset.Nonempty from ⟨∅, by simp⟩)
      (fun X => (X.card : ℤ) - (neighbors G X).card)
    change deficiencyA G A = _ at hmax
    rw [hmax]
    exact lower G A X cross (Finset.mem_powerset.mp hX)

end OMA.P_mo_112058

theorem OMA.solution : type_of% @OMA.S_mo_112058.main := by
  intro V _ _ G A h
  exact OMA.P_mo_112058.identity G A h
