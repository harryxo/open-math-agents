import OMAStatements.S_mo_282403
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_282403

namespace OMA.P_mo_282403

universe u v w

variable {J : Type u} [Category.{v} J]

private theorem colimit_equal_of_hom (F : J ⥤ Type w) {a b : F.Elements} (f : a ⟶ b) :
    F.ιColimitType a.1 a.2 = F.ιColimitType b.1 b.2 :=
  Quot.sound (show F.ColimitTypeRel a b from ⟨f.val, f.property.symm⟩)

private def componentsEquiv (F : J ⥤ Type w) :
    CategoryTheory.ConnectedComponents F.Elements ≃ F.ColimitType where
  toFun := _root_.Quotient.lift (fun a : F.Elements => F.ιColimitType a.1 a.2) (by
    intro a b h
    change Zigzag a b at h
    induction h with
    | refl => rfl
    | tail _ h ih =>
      refine ih.trans ?_
      rcases h with h | h <;> obtain ⟨f⟩ := h
      · exact colimit_equal_of_hom F f
      · exact (colimit_equal_of_hom F f).symm)
  invFun := Quot.lift (fun a : F.Elements => CategoryTheory.ConnectedComponents.mk a) (by
    intro a b h
    obtain ⟨f, hf⟩ := h
    exact _root_.Quotient.sound
      (Zigzag.of_hom (CategoryOfElements.homMk (F := F) a b f hf.symm)))
  left_inv := by
    intro a
    induction a using Quotient.inductionOn
    rfl
  right_inv := by
    intro a
    induction a using Quot.inductionOn
    rfl

theorem result (F : Jᵒᵖ ⥤ J ⥤ Type (max w u)) :
    ∃ e : CategoryTheory.ConnectedComponents (diagram F).Elements ≃ Types.coend F,
      ∀ (j : J) (x : (F.obj (op j)).obj j),
        e (CategoryTheory.ConnectedComponents.mk (diagonal F j x)) = Types.coend.ι F j x := by
  let G := diagram F
  let c := (G.coconeTypesEquiv).symm (Types.cowedge F)
  have hc : c.IsColimit :=
    (Types.isColimit_iff_coconeTypesIsColimit (Types.cowedge F)).mp
      ⟨Types.cowedgeIsColimit F⟩
  refine ⟨(componentsEquiv G).trans hc.equiv, ?_⟩
  intro j x
  change G.descColimitType c (G.ιColimitType (.right j) x) = Types.coend.ι F j x
  rfl

end OMA.P_mo_282403

theorem OMA.solution : type_of% @OMA.S_mo_282403.main := by
  intros
  apply OMA.P_mo_282403.result
