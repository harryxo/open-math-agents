import OMAStatements.S_mo_374445
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_374445

private abbrev V := FGModuleCat.{0} (ZMod 2)

private abbrev line : V := FGModuleCat.of (ZMod 2) (ZMod 2)

private theorem line_id_ne_zero : (𝟙 line : line ⟶ line) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg (fun f : line ⟶ line ↦ f.hom.hom (1 : ZMod 2)) h)

private theorem diagonal_not_full :
    ¬ (Functor.const (Discrete (Fin 2)) : V ⥤ Discrete (Fin 2) ⥤ V).Full := by
  intro h
  let F : V ⥤ Discrete (Fin 2) ⥤ V := Functor.const _
  let α : F.obj line ⟶ F.obj line :=
    Discrete.natTrans fun i ↦ if i.as = 0 then 𝟙 line else 0
  obtain ⟨f, hf⟩ := h.map_surjective α
  have h₀ : f = 𝟙 line := NatTrans.congr_app hf (Discrete.mk (0 : Fin 2))
  have h₁ : f = 0 := NatTrans.congr_app hf (Discrete.mk (1 : Fin 2))
  exact line_id_ne_zero (h₀.symm.trans h₁)

private theorem no_countable_products : ¬ HasLimitsOfShape (Discrete ℕ) V := by
  intro h
  let X : ℕ → V := fun _ ↦ line
  let P : V := ∏ᶜ X
  let : Finite P := Module.finite_of_finite (ZMod 2)
  let lift : ℕ → (line ⟶ P) := fun n ↦
    Pi.lift (f := X) fun i ↦ if i = n then 𝟙 line else 0
  have injective : Function.Injective (fun n ↦ (lift n).hom.hom (1 : ZMod 2)) := by
    intro n m hnm
    by_contra hne
    have evaluate (i : ℕ) :
        (lift i ≫ Pi.π X n).hom.hom (1 : ZMod 2) =
          (if n = i then 1 else 0 : ZMod 2) := by
      dsimp only [lift]
      rw [Pi.lift_π]
      split <;> rfl
    have e : (lift n ≫ Pi.π X n).hom.hom (1 : ZMod 2) =
        (lift m ≫ Pi.π X n).hom.hom (1 : ZMod 2) :=
      congrArg (Pi.π X n).hom.hom hnm
    rw [evaluate, evaluate, if_pos rfl, if_neg hne] at e
    exact one_ne_zero e
  have : Finite ℕ := Finite.of_injective _ injective
  exact not_finite ℕ

universe u w

private theorem no_module_equivalence {S : Type u} [Ring S]
    (e : V ≌ ModuleCat.{w} S) : False := by
  have : HasLimitsOfShape (Discrete ℕ) (ModuleCat.{w} S) :=
    ModuleCat.hasLimitsOfShape
  exact no_countable_products (Adjunction.hasLimitsOfShape_of_equivalence e.functor)

end OMA.P_mo_374445

open OMA.P_mo_374445

theorem OMA.solution : type_of% @OMA.S_mo_374445.main := by
  refine ⟨V, Discrete (Fin 2) ⥤ V, inferInstance, inferInstance, inferInstance,
    inferInstance, Functor.const _, inferInstance, diagonal_not_full,
    (colimConstAdj (J := Discrete (Fin 2)) (C := V)).isRightAdjoint,
    (constLimAdj (J := Discrete (Fin 2)) (C := V)).isLeftAdjoint, ?_⟩
  rintro ⟨⟨S, hS, ⟨eC⟩⟩, _⟩
  exact no_module_equivalence eC
