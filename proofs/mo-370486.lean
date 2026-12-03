import OMAStatements.S_mo_370486
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_370486

universe uI uC uD vI vC vD

variable {I : Type uI} {C : Type uC} {D : Type uD}
  [Category.{vI} I] [Category.{vC} C] [Category.{vD} D]
  (J : I ⥤ C) [J.Initial] {F : C ⥤ D} {X : D}

theorem cone_app_eq (α : (Functor.const C).obj X ⟶ F) {c c' : C} (f : c ⟶ c') :
    α.app c ≫ F.map f = α.app c' := by
  simpa using (α.naturality f).symm

theorem restrict_bijective :
    Function.Bijective (fun α : (Functor.const C).obj X ⟶ F => Functor.whiskerLeft J α) := by
  constructor
  · intro α β h
    ext c
    let i := Functor.Initial.lift J c
    let f := Functor.Initial.homToLift J c
    have hi : α.app (J.obj i) = β.app (J.obj i) :=
      congrArg (fun τ => NatTrans.app τ i) h
    rw [← cone_app_eq α f, ← cone_app_eq β f, hi]
  · intro β
    let t : Cone (J ⋙ F) := ⟨X, β⟩
    let α : (Functor.const C).obj X ⟶ F := (Functor.Initial.extendCone.obj t).π
    refine ⟨α, ?_⟩
    ext i
    exact Functor.Initial.limit_cone_comp_aux t i

end OMA.P_mo_370486

theorem OMA.solution : type_of% @OMA.S_mo_370486.main := by
  intro I C D _ _ _ J _ F G η hη X
  let ηJ := Functor.whiskerLeft J η
  have (i : I) : IsIso (ηJ.app i) := hη i
  have : IsIso ηJ := NatIso.isIso_of_isIso_app ηJ
  have hF := OMA.P_mo_370486.restrict_bijective (X := X) (F := F) J
  have hG := OMA.P_mo_370486.restrict_bijective (X := X) (F := G) J
  constructor
  · intro α β h
    apply hF.injective
    apply (cancel_mono ηJ).mp
    simpa only [Functor.whiskerLeft_comp] using
      congrArg (fun γ => Functor.whiskerLeft J γ) h
  · intro β
    obtain ⟨α, hα⟩ := hF.surjective (Functor.whiskerLeft J β ≫ inv ηJ)
    refine ⟨α, hG.injective ?_⟩
    change Functor.whiskerLeft J (α ≫ η) = Functor.whiskerLeft J β
    rw [Functor.whiskerLeft_comp]
    change Functor.whiskerLeft J α ≫ ηJ = Functor.whiskerLeft J β
    change Functor.whiskerLeft J α = Functor.whiskerLeft J β ≫ inv ηJ at hα
    rw [hα]
    simp
