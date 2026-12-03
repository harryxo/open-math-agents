import OMAStatements.S_mo_406497
import Mathlib

namespace OMA.P_mo_406497

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe u v

section Product

variable (D : Type u) [Category.{v} D] [Preadditive D]

/-- The product of covariant representable functors with values in abelian groups. -/
private def allHom : D ⥤ AddCommGrpCat.{max u v} where
  obj X := AddCommGrpCat.of ((Y : D) → (Y ⟶ X))
  map f := AddCommGrpCat.ofHom
    { toFun := fun a Y => a Y ≫ f
      map_zero' := by funext Y; exact zero_comp
      map_add' := by
        intro a b
        funext Y
        exact Preadditive.add_comp _ _ _ (a Y) (b Y) f }
  map_id X := AddCommGrpCat.ext (by intro a; funext Y; exact Category.comp_id (a Y))
  map_comp f g :=
    AddCommGrpCat.ext (by intro a; funext Y; exact (Category.assoc (a Y) f g).symm)

private instance : (allHom D).PreservesZeroMorphisms where
  map_zero X Y := AddCommGrpCat.ext (by intro a; funext Z; exact comp_zero)

private theorem allHom_zero_iff (X : D) :
    IsZero ((allHom D).obj X) ↔ IsZero X := by
  constructor
  · intro h
    classical
    let a : (Y : D) → (Y ⟶ X) := Pi.single X (𝟙 X)
    have hs : Subsingleton ((Y : D) → (Y ⟶ X)) := AddCommGrpCat.isZero_iff_subsingleton.mp h
    have heq : a = 0 := hs.elim _ _
    exact (IsZero.iff_id_eq_zero X).2 (by simpa [a] using congrFun heq X)
  · exact (allHom D).map_isZero

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

private instance : (allHom D).IsHomological where
  exact S hS := by
    rw [ShortComplex.ab_exact_iff]
    intro a ha
    have hz (Y : D) : a Y ≫ S.mor₂ = 0 := congrFun ha Y
    choose b hb using fun Y : D => S.coyoneda_exact₂ hS (a Y) (hz Y)
    exact ⟨b, funext (fun Y => (hb Y).symm)⟩

end Product

section Quotient

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [IsTriangulated T]
  (P : ObjectProperty T) [P.IsTriangulated] [P.IsStableUnderRetracts]

private theorem quotient_zero_iff (X : T) : IsZero (P.trW.Q.obj X) ↔ P X := by
  constructor
  · intro hX
    have heq : P.trW.Q.map (𝟙 X) = P.trW.Q.map (0 : X ⟶ X) := calc
      _ = 𝟙 (P.trW.Q.obj X) := P.trW.Q.map_id X
      _ = 0 := (IsZero.iff_id_eq_zero _).mp hX
      _ = _ := (P.trW.Q.map_zero X X).symm
    obtain ⟨Y, s, hs, hcomp⟩ :=
      (MorphismProperty.map_eq_iff_precomp P.trW.Q P.trW (𝟙 X) (0 : X ⟶ X)).mp heq
    have hs_zero : s = 0 := by simpa using hcomp
    obtain ⟨Z, g, h, hd⟩ := distinguished_cocone_triangle s
    have hZ : P Z := (P.trW_iff_of_distinguished _ hd).mp hs
    have hz : s ≫ 𝟙 X = 0 := (Category.comp_id s).trans hs_zero
    obtain ⟨r, hr⟩ := (Triangle.mk s g h).yoneda_exact₂ hd (𝟙 X) hz
    exact P.prop_of_retract ⟨g, r, hr.symm⟩ hZ
  · intro hX
    have hs : P.trW ((contractibleTriangle X).mor₂) :=
      (P.trW_iff_of_distinguished' _ (contractible_distinguished X)).2 hX
    have : IsIso (P.trW.Q.map (0 : X ⟶ 0)) :=
      Localization.inverts P.trW.Q P.trW _ hs
    exact (P.trW.Q.map_isZero (isZero_zero T)).of_iso (asIso (P.trW.Q.map (0 : X ⟶ 0)))

end Quotient

end OMA.P_mo_406497

open CategoryTheory CategoryTheory.Limits OMA.P_mo_406497 in
theorem OMA.solution : type_of% @OMA.S_mo_406497.main := by
  intro T _ _ _ _ _ _ _ P _ _
  let L := P.trW.Q
  have : L.IsTriangulated := Triangulated.Localization.isTriangulated_functor L P.trW
  let F := L ⋙ allHom P.trW.Localization
  refine ⟨F, inferInstance, ?_⟩
  funext X
  apply propext
  constructor
  · intro h
    have hz := (allHom_zero_iff _ _).mp (h 0)
    have hShift := (quotient_zero_iff P _).mp hz
    exact P.prop_of_iso ((shiftFunctorZero T ℤ).app X) hShift
  · intro h n
    exact (allHom_zero_iff _ _).mpr ((quotient_zero_iff P _).mpr (P.le_shift n _ h))
