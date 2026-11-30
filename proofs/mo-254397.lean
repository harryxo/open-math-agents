import OMAStatements.S_mo_254397
import Mathlib

open CategoryTheory OMA.S_mo_254397

theorem OMA.solution : type_of% @OMA.S_mo_254397.main := by
  intro d G M _ _ _ _ _ _ _ _ _ n c₁ c₂ h
  dsimp only
  let q := integerChains.map (orbitProjection G M)
  have naturality (c : ((integerChains.obj (TopCat.of M)).cycles n : Type _)) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality q n) c
  simp only [ModuleCat.comp_apply] at naturality
  rw [← naturality c₁, ← naturality c₂, h]
