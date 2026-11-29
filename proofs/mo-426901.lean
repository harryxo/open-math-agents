import OMAStatements.S_mo_426901
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_426901.main := by
  intro C _ _ A B X i j _ _ _ _ hInitial
  let first : A ⨿ B ⟶ A := coprod.desc (𝟙 A) 0
  let second : A ⨿ B ⟶ B := coprod.desc 0 (𝟙 B)
  have desc_eq : first ≫ i + second ≫ j = coprod.desc i j := by
    apply coprod.hom_ext <;> simp [first, second, coprod.inl_desc, coprod.inr_desc]
  have total : first ≫ coprod.inl + second ≫ coprod.inr = 𝟙 (A ⨿ B) := by
    apply coprod.hom_ext <;> simp [first, second, coprod.inl_desc, coprod.inr_desc]
  refine (Preadditive.mono_iff_cancel_zero _).mpr ?_
  intro Z f hf
  have sum_zero : (f ≫ first) ≫ i + (f ≫ second) ≫ j = 0 := by
    have h := congrArg (fun g : A ⨿ B ⟶ X => f ≫ g) desc_eq
    simpa only [Preadditive.comp_add, Category.assoc, hf] using h
  have compatible : (f ≫ first) ≫ i = (-(f ≫ second)) ≫ j := by
    rw [Preadditive.neg_comp]
    exact add_eq_zero_iff_eq_neg.mp sum_zero
  let lift := pullback.lift (f ≫ first) (-(f ≫ second)) compatible
  have lift_zero : lift = 0 := hInitial.isZero.eq_of_tgt _ _
  have first_zero : f ≫ first = 0 := by
    calc
      f ≫ first = lift ≫ pullback.fst i j := (pullback.lift_fst _ _ compatible).symm
      _ = 0 := by rw [lift_zero, zero_comp]
  have neg_second_zero : -(f ≫ second) = 0 := by
    calc
      -(f ≫ second) = lift ≫ pullback.snd i j := (pullback.lift_snd _ _ compatible).symm
      _ = 0 := by rw [lift_zero, zero_comp]
  have second_zero : f ≫ second = 0 := by simpa using neg_second_zero
  calc
    f = f ≫ (first ≫ coprod.inl + second ≫ coprod.inr) := by rw [total, Category.comp_id]
    _ = 0 := by
      simp only [Preadditive.comp_add, ← Category.assoc, first_zero, second_zero, zero_comp,
        add_zero]
