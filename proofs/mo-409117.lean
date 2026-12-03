import OMAStatements.S_mo_409117
import Mathlib

open Finset OMA.S_mo_409117

namespace OMA.P_mo_409117

private theorem feasible_on_all_edges {V E : Type*} [Fintype E] [DecidableEq V]
    [DecidableEq E] (N : Network V E ℝ) {s : Finset E} {f : E → ℝ}
    (hf : N.Feasible s f) : N.Feasible univ f :=
  ⟨hf.1, hf.2.1, subset_univ _⟩

private theorem toFinset_filter {E : Type*} [DecidableEq E]
    (edges : List E) (hEdges : ∀ e : E, e ∈ edges) (s : Finset E) :
    (edges.filter (fun e => decide (e ∈ s))).toFinset = s := by
  ext e
  simp [hEdges e]

end OMA.P_mo_409117

open OMA.P_mo_409117 in
theorem OMA.solution : type_of% @OMA.S_mo_409117.main := by
  intro V E _ _ _ _ N edges hEdges optimize hOptimize
  have hFull : edges.toFinset = univ := by
    ext e
    simp [hEdges e]
  have hEdgesPreserved : edges ∈ N.preservingSublists edges optimize := by
    simp [Network.preservingSublists, List.mem_sublists, hFull]
  unfold Network.minSupportMaxFlow
  split
  next best hBest =>
    have hBestMem : best ∈ (N.preservingSublists edges optimize).argmin
        (fun s => s.toFinset.card) := by simp [hBest]
    have hBestValue : N.balance (optimize best.toFinset) N.source =
        N.balance (optimize univ) N.source := by
      have h := List.argmin_mem hBestMem
      exact (List.mem_filter.mp h).2 |> of_decide_eq_true
    have hBestOpt := hOptimize best.toFinset
    refine ⟨⟨feasible_on_all_edges N hBestOpt.1, ?_⟩, ?_⟩
    · intro g hg
      rw [hBestValue]
      exact (hOptimize univ).2 g hg
    · intro g hg
      let s := edges.filter (fun e => decide (e ∈ positiveEdges g))
      have hs : s.toFinset = positiveEdges g := toFinset_filter edges hEdges _
      have hg' : N.Feasible s.toFinset g := ⟨hg.1.1, hg.1.2.1, by rw [hs]⟩
      have hgValue : N.balance g N.source = N.balance (optimize univ) N.source :=
        le_antisymm ((hOptimize univ).2 g hg.1) (hg.2 _ (hOptimize univ).1)
      have hsValue : N.balance (optimize s.toFinset) N.source =
          N.balance (optimize univ) N.source := by
        apply le_antisymm
        · exact (hOptimize univ).2 _ (feasible_on_all_edges N (hOptimize _).1)
        · rw [← hgValue]
          exact (hOptimize _).2 g hg'
      have hsMem : s ∈ N.preservingSublists edges optimize := by
        apply List.mem_filter.mpr
        exact ⟨List.mem_sublists.mpr List.filter_sublist, decide_eq_true hsValue⟩
      calc
        (positiveEdges (optimize best.toFinset)).card ≤ best.toFinset.card :=
          card_le_card hBestOpt.1.2.2
        _ ≤ s.toFinset.card :=
          List.le_of_mem_argmin (f := fun t : List E => t.toFinset.card) hsMem hBestMem
        _ = (positiveEdges g).card := congrArg Finset.card hs
  next hNone =>
    have hEmpty := List.argmin_eq_none.mp hNone
    rw [hEmpty] at hEdgesPreserved
    exact (List.not_mem_nil hEdgesPreserved).elim
