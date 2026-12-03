import Mathlib

/-!
Weak equivalences of left Bousfield localizations

Source: https://mathoverflow.net/questions/150415
Credit: @harryxo

The source gives two model structures M₀ and M₁ on the same category, with
C₁ ⊆ C₀, F₀ ⊆ F₁, and W₀ ⊆ W₁. It asks when the weak equivalences
of the left Bousfield localization M₂ of M₀ at W₁ coincide with W₁.

Formalization notes:
* Three explicit Mathlib model structures use a single underlying complete
  and cocomplete category. In a left Bousfield localization at W₁ the
  cofibrations remain C₀ and the weak equivalences include W₁. The theorem
  applies using these two properties of the localized model structure.
* The criterion is that each object admits an original W₁-equivalence
  from it to an M₂-fibrant object. In a left Bousfield localization, such
  objects are the M₀-fibrant W₁-local objects. Fibrancy is expressed by
  the map to the terminal object belonging to F₂.
* A disproof would contradict one of the directions of this criterion.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

namespace OMA.S_mo_150415

abbrev cof {C : Type*} [Category C] (M : ModelCategory C) : MorphismProperty C :=
  @cofibrations C _ M.categoryWithCofibrations

abbrev fib {C : Type*} [Category C] (M : ModelCategory C) : MorphismProperty C :=
  @fibrations C _ M.categoryWithFibrations

abbrev weak {C : Type*} [Category C] (M : ModelCategory C) : MorphismProperty C :=
  @weakEquivalences C _ M.categoryWithWeakEquivalences

theorem main : ∀ (C : Type*) [Category C] [HasLimits C] [HasColimits C]
    (M₀ M₁ M₂ : ModelCategory C),
    cof M₁ ≤ cof M₀ → fib M₀ ≤ fib M₁ → weak M₀ ≤ weak M₁ →
    cof M₂ = cof M₀ → weak M₁ ≤ weak M₂ →
    (weak M₁ = weak M₂ ↔
      ∀ X : C, ∃ (Y : C) (q : X ⟶ Y), weak M₁ q ∧ fib M₂ (terminal.from Y)) := by
  sorry

end OMA.S_mo_150415
