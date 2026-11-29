import OMAStatements.S_mo_149684
import Mathlib

open Set
open scoped Matroid

namespace OMA.P_mo_149684

private theorem spanning_circuit_iff {α : Type*} {M : Matroid α} {C : Set α}
    (hC : C.Nonempty) (hCE : C ⊆ M.E) :
    M.IsCircuit C ∧ M.Spanning C ↔ ∀ e ∈ C, M.IsBase (C \ {e}) := by
  constructor
  · rintro ⟨hcircuit, hspan⟩ e he
    exact (hcircuit.sdiff_singleton_isBasis he).isBase_of_spanning hspan
  · intro h
    obtain ⟨e, he⟩ := hC
    refine ⟨?_, (h e he).spanning_of_superset sdiff_subset hCE⟩
    rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨(Matroid.not_indep_iff hCE).mp ?_, fun x hx ↦ (h x hx).indep⟩
    intro hindep
    have heq := (h e he).eq_of_subset_indep hindep sdiff_subset
    have hem : e ∈ C \ {e} := by rwa [heq]
    exact hem.2 rfl

private theorem dual_base_sdiff_iff {α : Type*} {M : Matroid α} {C : Set α}
    (hCE : C ⊆ M.E) {e : α} (he : e ∈ C) :
    M✶.IsBase (C \ {e}) ↔ M.IsBase (insert e (M.E \ C)) := by
  have hcompl : M.E \ (C \ {e}) = insert e (M.E \ C) := by
    ext x
    by_cases hxe : x = e
    · subst x
      simp [hCE he]
    · simp [hxe]
  rw [Matroid.dual_isBase_iff (sdiff_subset.trans hCE), hcompl]

end OMA.P_mo_149684

theorem OMA.solution : type_of% @OMA.S_mo_149684.main := by
  intro α M
  constructor
  · rintro ⟨C, hcircuit, hspan, hdualCircuit, hdualSpan⟩
    have hCE := hcircuit.subset_ground
    have hdualCE : C ⊆ M✶.E := hdualCircuit.subset_ground
    refine ⟨C, hcircuit.nonempty, hCE, fun e he ↦ ⟨?_, ?_⟩⟩
    · exact (OMA.P_mo_149684.spanning_circuit_iff hcircuit.nonempty hCE).mp
        ⟨hcircuit, hspan⟩ e he
    · exact (OMA.P_mo_149684.dual_base_sdiff_iff hCE he).mp
        ((OMA.P_mo_149684.spanning_circuit_iff hcircuit.nonempty hdualCE).mp
          ⟨hdualCircuit, hdualSpan⟩ e he)
  · rintro ⟨C, hC, hCE, h⟩
    have hdualCE : C ⊆ M✶.E := by simpa using hCE
    obtain ⟨hcircuit, hspan⟩ :=
      (OMA.P_mo_149684.spanning_circuit_iff hC hCE).mpr (fun e he ↦ (h e he).1)
    obtain ⟨hdualCircuit, hdualSpan⟩ :=
      (OMA.P_mo_149684.spanning_circuit_iff hC hdualCE).mpr
        (fun e he ↦ (OMA.P_mo_149684.dual_base_sdiff_iff hCE he).mpr (h e he).2)
    exact ⟨C, hcircuit, hspan, hdualCircuit, hdualSpan⟩
