import OMAStatements.S_mo_327708
import Mathlib

namespace OMA.P_mo_327708

private theorem edge_bound (V : Type*) [Fintype V] [PartialOrder V] :
    (SimpleGraph.hasse V).edgeSet.ncard ≤ Fintype.card V ^ 2 / 4 := by
  classical
  have h := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2)
    (SimpleGraph.cliqueFree_hasse_three (α := V))
  have hchoose : (Fintype.card V % 2).choose 2 = 0 :=
    Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by decide))
  have hbound : (SimpleGraph.hasse V).edgeFinset.card ≤
      (Fintype.card V ^ 2 - (Fintype.card V % 2) ^ 2) / 4 := by
    simpa [hchoose] using h
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  exact hbound.trans (Nat.div_le_div_right (Nat.sub_le _ _))

private theorem no_lt_of_complemented_lowerSets {V : Type*} [PartialOrder V]
    [ComplementedLattice (LowerSet V)] (x y : V) (hxy : x < y) : False := by
  obtain ⟨T, hT⟩ := exists_isCompl (LowerSet.Iic x)
  have hyTop : y ∈ LowerSet.Iic x ⊔ T := by
    rw [hT.sup_eq_top]
    simp
  have hyT : y ∈ T := (LowerSet.mem_sup_iff.mp hyTop).resolve_left (by
    simpa only [LowerSet.mem_Iic_iff] using (not_le_of_gt hxy))
  have hxT : x ∈ T := T.lower hxy.le hyT
  have hx : x ∈ LowerSet.Iic x ⊓ T := LowerSet.mem_inf_iff.mpr ⟨by simp, hxT⟩
  rw [hT.inf_eq_bot] at hx
  exact LowerSet.notMem_bot hx

private theorem hasse_eq_bot_of_complemented_lowerSets (V : Type*) [PartialOrder V]
    [ComplementedLattice (LowerSet V)] : SimpleGraph.hasse V = ⊥ := by
  ext x y
  change (x ⋖ y ∨ y ⋖ x) ↔ False
  refine ⟨?_, False.elim⟩
  rintro (h | h)
  · exact no_lt_of_complemented_lowerSets x y h.lt
  · exact no_lt_of_complemented_lowerSets y x h.lt

private theorem card_le_two_of_complete (V : Type*) [Fintype V] [PartialOrder V]
    (hcomplete : SimpleGraph.hasse V = ⊤) : Fintype.card V ≤ 2 := by
  classical
  by_contra! hcard
  have hthree : 3 ≤ Fintype.card V := by omega
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := Finset.univ) (n := 3)
    (by simpa using hthree : 3 ≤ (Finset.univ : Finset V).card)
  have hfree := SimpleGraph.cliqueFree_hasse_three (α := V)
  rw [hcomplete] at hfree
  exact hfree s ⟨SimpleGraph.IsClique.top (s : Set V), hs⟩

end OMA.P_mo_327708

open OMA.P_mo_327708

theorem OMA.solution : type_of% @OMA.S_mo_327708.main := by
  intro k A M V _ _ _ _ _ _ _ _ _ _ diagram
  refine ⟨edge_bound V, ?_, card_le_two_of_complete V⟩
  intro h
  letI : IsSemisimpleModule A M := h
  letI : ComplementedLattice (LowerSet V) := diagram.complementedLattice_iff.mpr inferInstance
  exact hasse_eq_bot_of_complemented_lowerSets V
