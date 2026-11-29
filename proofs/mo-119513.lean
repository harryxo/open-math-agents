import OMAStatements.S_mo_119513
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_119513

open CochainComplex.mappingCone
open OMA.S_mo_119513 (squareHomotopy)

private theorem coneMap_isHomotopyEquiv {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C]
    {X₁ X₁' X₂ X₂' : CochainComplex C ℤ}
    (e₁ : HomotopyEquiv X₁ X₁') (e₂ : HomotopyEquiv X₂ X₂') (f : X₁ ⟶ X₂) :
    ∃ e : HomotopyEquiv (CochainComplex.mappingCone f)
        (CochainComplex.mappingCone (e₁.inv ≫ f ≫ e₂.hom)),
      e.hom = mapOfHomotopy (squareHomotopy e₁ e₂ f) := by
  let square := squareHomotopy e₁ e₂ f
  let mapOfTriangles := trianglehMapOfHomotopy square
  have h₁ : IsIso mapOfTriangles.hom₁ := by
    change IsIso (HomotopyCategory.isoOfHomotopyEquiv e₁).hom
    infer_instance
  have h₂ : IsIso mapOfTriangles.hom₂ := by
    change IsIso (HomotopyCategory.isoOfHomotopyEquiv e₂).hom
    infer_instance
  have h₃ : IsIso mapOfTriangles.hom₃ :=
    Pretriangulated.isIso₃_of_isIso₁₂ mapOfTriangles
      (HomotopyCategory.mappingCone_triangleh_distinguished f)
      (HomotopyCategory.mappingCone_triangleh_distinguished (e₁.inv ≫ f ≫ e₂.hom))
      h₁ h₂
  exact (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences
    (mapOfHomotopy square)).mp h₃

end OMA.P_mo_119513

theorem OMA.solution : type_of% @OMA.S_mo_119513.main := by
  intro C _ _ _ _ X₁ X₁' X₂ X₂' e₁ e₂ f
  exact OMA.P_mo_119513.coneMap_isHomotopyEquiv e₁ e₂ f
