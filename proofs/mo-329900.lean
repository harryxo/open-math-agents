import OMAStatements.S_mo_329900
import Mathlib

namespace OMA.P_mo_329900

variable {K V : Type*} [Field K] [AddCommGroup V]
  [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]

private def idealOfSubmodule (W : Submodule K V) : Ideal (TrivSqZeroExt K V) where
  carrier := {x | x.fst = 0 ∧ x.snd ∈ W}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨by simp [hx.1, hy.1], by simpa using W.add_mem hx.2 hy.2⟩
  smul_mem' := by
    intro a x hx
    change (a * x).fst = 0 ∧ (a * x).snd ∈ W
    exact ⟨by simp [hx.1], by simpa [hx.1] using W.smul_mem a.fst hx.2⟩

private theorem fst_eq_zero_of_mem_proper
    {I : Ideal (TrivSqZeroExt K V)} (hI : I ≠ ⊤)
    {x : TrivSqZeroExt K V} (hx : x ∈ I) : x.fst = 0 := by
  by_contra h
  exact hI (I.eq_top_of_isUnit_mem hx
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)))

private def properIdealEquivSubmodule :
    {I : Ideal (TrivSqZeroExt K V) // I ≠ ⊤} ≃ Submodule K V where
  toFun I := (I.val.restrictScalars K).comap (TrivSqZeroExt.inrHom K V)
  invFun W := ⟨idealOfSubmodule W, by
    intro h
    have hOne : (1 : TrivSqZeroExt K V) ∈ idealOfSubmodule W := by simp [h]
    exact one_ne_zero hOne.1⟩
  left_inv I := by
    apply Subtype.ext
    ext x
    change (x.fst = 0 ∧ TrivSqZeroExt.inr x.snd ∈ I.val) ↔ x ∈ I.val
    have identify (h : x.fst = 0) : x = TrivSqZeroExt.inr x.snd :=
      TrivSqZeroExt.ext (by simpa using h) (by simp)
    constructor
    · rintro ⟨h, hx⟩
      rw [identify h]
      exact hx
    · intro hx
      have h := fst_eq_zero_of_mem_proper I.property hx
      exact ⟨h, (identify h) ▸ hx⟩
  right_inv W := by
    ext x
    change (TrivSqZeroExt.inr x : TrivSqZeroExt K V).fst = 0 ∧
      (TrivSqZeroExt.inr x : TrivSqZeroExt K V).snd ∈ W ↔ x ∈ W
    simp

private theorem card_nonzero_ideals :
    Nat.card {I : Ideal (TrivSqZeroExt K V) // I ≠ ⊥} = Nat.card (Submodule K V) := by
  classical
  let e : Ideal (TrivSqZeroExt K V) ≃ Ideal (TrivSqZeroExt K V) := Equiv.swap ⊥ ⊤
  have hbot : e ⊥ = ⊤ := Equiv.swap_apply_left _ _
  let restrict : {I : Ideal (TrivSqZeroExt K V) // I ≠ ⊥} ≃
      {I : Ideal (TrivSqZeroExt K V) // I ≠ ⊤} :=
    Equiv.subtypeEquiv e fun I => by
      rw [← hbot]
      exact ⟨e.injective.ne, fun h heq => h (congrArg e heq)⟩
  exact Nat.card_congr (restrict.trans properIdealEquivSubmodule)

end OMA.P_mo_329900

theorem OMA.solution : type_of% @OMA.S_mo_329900.main := by
  intro K _ _ n _
  exact OMA.P_mo_329900.card_nonzero_ideals
