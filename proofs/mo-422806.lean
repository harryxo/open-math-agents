import OMAStatements.S_mo_422806
import Mathlib

open OMA.S_mo_422806

theorem OMA.solution : type_of% @OMA.S_mo_422806.main := by
  intro W A _ belief hBelief s _ _ p
  let update : Set W →o Set W :=
    { toFun := fun q => thresholdBelief belief s (p ∩ q)
      monotone' := by
        intro q r h w hw
        obtain ⟨S, hS, hsupport⟩ := hw
        have hinter : p ∩ q ⊆ p ∩ r := fun _ hx => ⟨hx.1, h hx.2⟩
        refine ⟨S, hS, ?_⟩
        intro a ha
        exact hBelief a hinter (hsupport a ha) }
  exact ⟨update.gfp, update.map_gfp.symm⟩
