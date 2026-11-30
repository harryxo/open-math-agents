import OMAStatements.S_mo_390428
import Mathlib

open CategoryTheory MonoidalCategory

namespace OMA.P_mo_390428

universe v u

private theorem point_action {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y : C} (i : 𝟙_ C ⟶ X) (f : X ⟶ Y) (a : 𝟙_ C ⟶ 𝟙_ C) :
    i ≫ (ρ_ X).inv ≫ (f ⊗ₘ a) ≫ (ρ_ Y).hom = a ≫ i ≫ f := by
  rw [rightUnitor_inv_naturality_assoc, whiskerRight_comp_tensorHom_assoc,
    ← unitors_inv_equal, leftUnitor_inv_comp_tensorHom_assoc,
    rightUnitor_naturality, unitors_inv_equal]
  simp

end OMA.P_mo_390428

theorem OMA.solution : type_of% @OMA.S_mo_390428.main := by
  intro C _ _ X Y f hpoint a hfix
  obtain ⟨i, hi⟩ := hpoint
  apply (cancel_mono (i ≫ f)).mp
  simpa only [Category.id_comp, OMA.P_mo_390428.point_action] using
    congrArg (fun k : X ⟶ Y => i ≫ k) hfix
