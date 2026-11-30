import OMAStatements.S_mo_268602
import Mathlib

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.Functor.LaxMonoidal
open OMA.S_mo_268602

namespace OMA.P_mo_268602

private theorem comparison_on_point {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (F : C ⥤ D) [F.Monoidal] (X Y : C) (p : 𝟙_ C ⟶ (ihom X).obj Y) :
    uncurry' ((ε F ≫ F.map p) ≫ comparison F X Y) = F.map (uncurry' p) := by
  unfold comparison uncurry'
  rw [uncurry_natural_left, uncurry_curry, uncurry_eq]
  simp only [whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
    right_unitality_inv_assoc, Functor.map_comp]

end OMA.P_mo_268602

open OMA.P_mo_268602

theorem OMA.solution : type_of% @OMA.S_mo_268602.main := by
  intro C D _ _ _ _ _ _ F _ _ hSeparator hLift X Y
  have hPoints : Function.Injective
      (fun p : 𝟙_ D ⟶ F.obj ((ihom X).obj Y) => p ≫ comparison F X Y) := by
    intro a b hab
    obtain ⟨a', rfl⟩ := hLift ((ihom X).obj Y) a
    obtain ⟨b', rfl⟩ := hLift ((ihom X).obj Y) b
    have h := congrArg
      (fun p : 𝟙_ D ⟶ (ihom (F.obj X)).obj (F.obj Y) => uncurry' p) hab
    simp only [comparison_on_point] at h
    have heq : a' = b' := uncurry'_injective (F.map_injective h)
    rw [heq]
  constructor
  intro Z f g h
  apply hSeparator.def f g
  intro p
  apply hPoints
  simp only [Category.assoc, h]
