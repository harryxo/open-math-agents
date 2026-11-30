import OMAStatements.S_mo_281390
import Mathlib

open OMA.S_mo_281390

namespace OMA.P_mo_281390

private theorem equivalent_refl {n : ℕ} (S : Finset (Permutation n)) :
    CayleyEquivalent S S :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

private theorem equivalent_symm {n : ℕ} {S T : Finset (Permutation n)}
    (h : CayleyEquivalent S T) : CayleyEquivalent T S := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun x y => by simpa using (he (e.symm x) (e.symm y)).symm⟩

private theorem equivalent_trans {n : ℕ} {S T U : Finset (Permutation n)}
    (hST : CayleyEquivalent S T) (hTU : CayleyEquivalent T U) : CayleyEquivalent S U := by
  obtain ⟨e, he⟩ := hST
  obtain ⟨f, hf⟩ := hTU
  exact ⟨e.trans f, fun x y => (he x y).trans (hf (e x) (e y))⟩

theorem mem_candidates_iff {n k : ℕ} (S : Finset (Permutation n)) :
    S ∈ candidates n k ↔ S.card = k := by
  let permutations := permsOfList (List.finRange n)
  have hnodup : permutations.Nodup := nodup_permsOfList (List.nodup_finRange n)
  change S ∈ (permutations.sublistsLen k).map List.toFinset ↔ S.card = k
  constructor
  · intro h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hl
    exact (List.toFinset_card_of_nodup (hnodup.sublist hsub)).trans hlen
  · intro h
    let selected := permutations.filter fun p => decide (p ∈ S)
    have hsub : List.Sublist selected permutations := List.filter_sublist
    have hselected : selected.toFinset = S := by
      ext p
      have hp : p ∈ permutations :=
        mem_permsOfList_of_mem (fun _ _ => List.mem_finRange _)
      simp [selected, hp]
    have hlen : selected.length = k := by
      rw [← List.toFinset_card_of_nodup (hnodup.sublist hsub), hselected, h]
    exact List.mem_map.mpr ⟨selected, List.mem_sublistsLen.mpr ⟨hsub, hlen⟩, hselected⟩

theorem keep_spec {n : ℕ} (l : List (Finset (Permutation n))) :
    (keepRepresentatives l).Nodup ∧
    (keepRepresentatives l) ⊆ l ∧
    ∀ A ∈ l, ∃! T, T ∈ keepRepresentatives l ∧ CayleyEquivalent A T := by
  induction l with
  | nil => simp [keepRepresentatives]
  | cons S rest ih =>
    obtain ⟨hnodup, hsubset, hunique⟩ := ih
    have hany : (keepRepresentatives rest).any (fun T => decide (CayleyEquivalent S T)) = true ↔
        ∃ T ∈ keepRepresentatives rest, CayleyEquivalent S T := by
      simp [List.any_eq_true]
    by_cases h : (keepRepresentatives rest).any (fun T => decide (CayleyEquivalent S T)) = true
    · simp only [keepRepresentatives, h, if_true]
      refine ⟨hnodup, fun _ hT => List.mem_cons_of_mem _ (hsubset hT), ?_⟩
      intro A hA
      rcases List.mem_cons.mp hA with hAS | hA
      · subst A
        obtain ⟨T, hT, hST⟩ := hany.mp h
        obtain ⟨R, hR, hRuniq⟩ := hunique T (hsubset hT)
        refine ⟨R, ⟨hR.1, equivalent_trans hST hR.2⟩, ?_⟩
        intro Q hQ
        exact hRuniq Q ⟨hQ.1, equivalent_trans (equivalent_symm hST) hQ.2⟩
      · exact hunique A hA
    · simp only [keepRepresentatives, h]
      have hno (T : Finset (Permutation n)) (hT : T ∈ keepRepresentatives rest) :
          ¬ CayleyEquivalent S T := fun hST => h (hany.mpr ⟨T, hT, hST⟩)
      refine ⟨List.nodup_cons.mpr ⟨fun hS => hno S hS (equivalent_refl S), hnodup⟩, ?_, ?_⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsubset hT)
      · intro A hA
        rcases List.mem_cons.mp hA with hAS | hA
        · subst A
          refine ⟨S, ⟨List.mem_cons_self, equivalent_refl S⟩, ?_⟩
          intro T hT
          rcases List.mem_cons.mp hT.1 with hEq | hTmem
          · exact hEq
          · exact (hno T hTmem hT.2).elim
        · obtain ⟨R, hR, hRuniq⟩ := hunique A hA
          refine ⟨R, ⟨List.mem_cons_of_mem _ hR.1, hR.2⟩, ?_⟩
          intro T hT
          rcases List.mem_cons.mp hT.1 with rfl | hTmem
          · exact (hno R hR.1 (equivalent_trans (equivalent_symm hT.2) hR.2)).elim
          · exact hRuniq T ⟨hTmem, hT.2⟩

end OMA.P_mo_281390

open OMA.P_mo_281390

theorem OMA.solution : type_of% @OMA.S_mo_281390.main := by
  intro n k
  obtain ⟨hnodup, hsubset, hunique⟩ := keep_spec (candidates n k)
  exact ⟨hnodup, fun T hT => (mem_candidates_iff T).mp (hsubset hT),
    fun S hS => hunique S ((mem_candidates_iff S).mpr hS)⟩
