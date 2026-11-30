import OMAStatements.S_mo_131635
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_131635

namespace OMA.P_mo_131635

universe u v

variable {C : Type u} [Category.{v} C] {A B : C}

private def expand (d : Contracted A B) : Diagram A B :=
  ⟨d.ends, d.ends.U, d.ends.V, 𝟙 _, d.left, 𝟙 _, d.right⟩

private theorem slide_from_expansion (d : Diagram A B) :
    Quot.mk (Slide A B) (expand d.contract) = Quot.mk (Slide A B) d := by
  rcases d with ⟨o, X, Y, p, q, r, s⟩
  calc
    _ = Quot.mk (Slide A B) ⟨o, o.U, Y, 𝟙 _, p ≫ q, r, s⟩ := by
      simpa [expand, Diagram.contract] using
        (Quot.sound (Slide.right (o := o) (𝟙 o.U) (p ≫ q) (𝟙 o.V) r s))
    _ = _ := by
      simpa using (Quot.sound (Slide.left (o := o) (𝟙 o.U) p q r s))

private def coendEquiv (A B : C) : Quot (Slide A B) ≃ Contracted A B where
  toFun := Quot.lift Diagram.contract (by
    intro d e h
    cases h <;> simp [Diagram.contract, Category.assoc])
  invFun d := Quot.mk _ (expand d)
  left_inv x := Quot.inductionOn x slide_from_expansion
  right_inv d := by cases d; simp [expand, Diagram.contract]

end OMA.P_mo_131635

open OMA.P_mo_131635

theorem OMA.solution : type_of% @OMA.S_mo_131635.main := by
  intro C _ _
  refine ⟨coendEquiv, ?_, ?_⟩
  · intros
    rfl
  · intro A A' B B' a b d
    cases d
    simp [coendEquiv, Diagram.contract, Diagram.postcompose, Contracted.pullbackSpan,
      Span.postcompose, Category.assoc]
