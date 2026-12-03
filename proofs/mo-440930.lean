import OMAStatements.S_mo_440930
import Mathlib

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace OMA.P_mo_440930

private abbrev V := ModuleCat.{0} ℚ

private def negateIdentity : 𝟭 V ≅ 𝟭 V :=
  NatIso.ofComponents (fun M => {
    hom := -(𝟙 M)
    inv := -(𝟙 M)
    hom_inv_id := by simp
    inv_hom_id := by simp
  }) (by
    intro M N f
    change f ≫ (-(𝟙 N)) = (-(𝟙 M)) ≫ f
    simp)

theorem exampleOverRationals : OMA.S_mo_440930.HasRightUnitCounterexample V := by
  let U : V := 𝟙_ V
  let u : tensorUnitLeft V ≅ 𝟭 V := leftUnitorNatIso V ≪≫ negateIdentity
  refine ⟨associatorNatIso V, u, U, U, ?_⟩
  intro h
  change (α_ U U U).hom ≫ (U ◁ u.hom.app U) = (ρ_ U).hom ▷ U at h
  have hu : u.hom.app U = -(λ_ U).hom := by
    change (λ_ U).hom ≫ (-(𝟙 U)) = _
    simp
  rw [hu] at h
  have hscalar := congrArg (fun f : (U ⊗ U) ⊗ U ⟶ U ⊗ U =>
    (λ_ U).hom (f (((1 : U) ⊗ₜ[ℚ] (1 : U)) ⊗ₜ[ℚ] (1 : U)))) h
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.associator_hom_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply] at hscalar
  change (TensorProduct.lid ℚ ℚ) ((1 : ℚ) ⊗ₜ[ℚ]
      (-(TensorProduct.lid ℚ ℚ) ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)))) =
    (TensorProduct.lid ℚ ℚ) ((TensorProduct.rid ℚ ℚ) ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ]
      (1 : ℚ)) at hscalar
  norm_num [TensorProduct.lid_tmul, TensorProduct.rid_tmul] at hscalar

end OMA.P_mo_440930

theorem OMA.solution : type_of% @OMA.S_mo_440930.main := by
  refine ⟨ModuleCat.{0} ℚ, inferInstance, inferInstance, ⟨inferInstance⟩,
    ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ?_⟩
  exact OMA.P_mo_440930.exampleOverRationals
