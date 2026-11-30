import Mathlib

/-!
# Virtual generators

Source: https://mathoverflow.net/questions/312051
Credit: @harryxo

Q1 asks for a category with a virtual generator and no generator.

Formalization notes

* `Type` is the category of small sets and functions.
* A virtual generator is a faithful functor to sets that preserves limits of every
  connected diagram. The universe parameters describe the size of the diagrams.
* A generator is a single object with faithful covariant hom functor, called
  `IsSeparator` in Mathlib. The category and its category structure are existentially
  quantified. `main` asserts that such an example exists.
-/

open CategoryTheory CategoryTheory.Limits

universe v u

namespace OMA.S_mo_312051

theorem main :
    ∃ (C : Type 1) (_ : Category.{0} C) (F : C ⥤ Type),
      F.Faithful ∧
        (∀ (J : Type u) (_ : Category.{v} J), IsConnected J → PreservesLimitsOfShape J F) ∧
        (∀ G : C, ¬ IsSeparator G) := by
  sorry

end OMA.S_mo_312051
