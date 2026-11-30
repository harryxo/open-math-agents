import Mathlib

/-!
# R[[X]] flat as a R[X]-module?

Source: https://mathoverflow.net/questions/173369

The question: I assume that `R[X] → R[[X]]` is not flat in general, but are any conditions on a
commutative ring `R` known such that `R[[X]]` is flat as an `R[X]`-module? Would `R` noetherian be
enough?

`main` answers the precise question asked (would `R` noetherian be enough?) affirmatively: for
every commutative noetherian ring `R`, the power series ring `R⟦X⟧` is a flat module over the
polynomial ring `R[X]`. A disproof would exhibit a commutative noetherian ring `R` for which
`R⟦X⟧` is not flat over `R[X]`.

Formalization notes:
* `R[X]` is Mathlib's `Polynomial R` and `R⟦X⟧` is Mathlib's `PowerSeries R`; the `R[X]`-module
  structure on `R⟦X⟧` is the canonical one, given by the inclusion of polynomials into power
  series (the instance `PowerSeries.algebraPolynomial`), exactly the map `R[X] → R[[X]]` of the
  question.
* Commutative ring is `CommRing`, noetherian is `IsNoetherianRing`, flat is `Module.Flat`.
* The ring is taken in `Type` (universe 0), which is no loss for the question.
-/

namespace OMA.S_mo_173369

open Polynomial PowerSeries

theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R], Module.Flat R[X] R⟦X⟧ := by
  sorry

end OMA.S_mo_173369
