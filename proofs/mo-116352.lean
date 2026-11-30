import OMAStatements.S_mo_116352
import Mathlib

namespace OMA.P_mo_116352

open RingTheory.Sequence

theorem prefix_regular {R : Type*} [CommRing R] (rs₁ rs₂ : List R)
    (h : RingTheory.Sequence.IsRegular R (rs₁ ++ rs₂)) :
    RingTheory.Sequence.IsRegular R rs₁ := by
  have hw := (isWeaklyRegular_append_iff R rs₁ rs₂).mp h.toIsWeaklyRegular
  refine ⟨hw.1, ?_⟩
  intro heq
  apply h.top_ne_smul
  have hle : Ideal.ofList rs₁ ≤ Ideal.ofList (rs₁ ++ rs₂) := by
    rw [Ideal.ofList_append]
    exact le_sup_left
  exact le_antisymm (heq.le.trans (Submodule.smul_mono_left hle)) le_top

end OMA.P_mo_116352

theorem OMA.solution : type_of% @OMA.S_mo_116352.main := by
  intro k _ N fs f _ hX
  exact OMA.P_mo_116352.prefix_regular fs [f] hX
