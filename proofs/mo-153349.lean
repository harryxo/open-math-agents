import OMAStatements.S_mo_153349
import Mathlib

namespace OMA.P_mo_153349

open OMA.S_mo_153349

universe u v

theorem never_raises {I : Type u} (willing : Ordinal.{v} → Set I → I → Prop) :
    ∀ day : Ordinal.{v}, ∀ B : Set I, B.Infinite → ∀ i : I, ¬ raises willing day B i := by
  intro day
  induction day using WellFoundedLT.induction with
  | _ day ih =>
  intro B hB i h
  rw [raises] at h
  obtain ⟨_, h⟩ := h
  have hist : ∀ B' : Set I, B'.Infinite → ∀ d, d < day → ∀ j, j ≠ i →
      (raises willing d B' j ↔ raises willing d B j) :=
    fun B' hB' d hd j _ => iff_of_false (ih d hd B' hB' j) (ih d hd B hB j)
  have hI : (insert i B).Infinite := hB.mono (Set.subset_insert _ _)
  have hD : (B \ {i}).Infinite := hB.diff (Set.finite_singleton i)
  have h1 := h (insert i B) hI.nonempty
    (by intro j hj; simp [Set.mem_insert_iff, hj]) (hist _ hI)
  have h2 := h (B \ {i}) hD.nonempty
    (by intro j hj; simp [hj]) (hist _ hD)
  have a : i ∈ B := h1.mp (Set.mem_insert _ _)
  exact (h2.mpr a).2 (Set.mem_singleton i)

end OMA.P_mo_153349

theorem OMA.solution : type_of% @OMA.S_mo_153349.main := by
  intro I _ willing ⟨day, i, h⟩
  exact OMA.P_mo_153349.never_raises willing day Set.univ Set.infinite_univ i h
