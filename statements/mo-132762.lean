import Mathlib

/-!
# Is the truth-operation AND easy (or very easy)?

Source: https://mathoverflow.net/questions/132762

All rings are commutative with 1. For a ring `B`, a prime ideal `𝔭 ⊂ B` and an `n`-ary
truth-operation `o`, the triple `(o, 𝔭, B)` is called `A`-guessable (for an `A`-algebra `B`) if
there is a polynomial `f_o ∈ A[T_1, …, T_n]` such that for all `x_1, …, x_n ∈ B`,
`[f_o(x_1, …, x_n) ∈ 𝔭] = o([x_1 ∈ 𝔭], …, [x_n ∈ 𝔭])`. The triple is guessable if it is
`B`-guessable. The operation `o` is *easy* if every triple `(o, 𝔭, B)` is guessable, and
*very easy* if every triple `(o, 𝔭, B)` is `ℤ`-guessable.

Question 1 of the post asks which operations are (very) easy, and in particular:
*I would like to know if `∧` is (very) easy.*

`main` states that the binary operation `∧` is neither easy nor very easy: it is not the case
that every prime ideal of every commutative ring admits such a polynomial with coefficients in
the ring, and not the case that every one admits such a polynomial with integer coefficients.
A disproof would show that `∧` is easy or very easy.

## Formalization notes

* `∧` is the binary operation (`n = 2`), so the variables are indexed by `Fin 2`.
* Truth values are modelled by propositions: `[y ∈ 𝔭] = o([x_1 ∈ 𝔭], [x_2 ∈ 𝔭])` becomes
  `y ∈ 𝔭 ↔ (x 0 ∈ 𝔭 ∧ x 1 ∈ 𝔭)`.
* `GuessableAnd B P`: some `f : MvPolynomial (Fin 2) B` works, evaluated with
  `MvPolynomial.eval x` (the identity structure map `B → B`).
* `IntGuessableAnd B P`: some `f : MvPolynomial (Fin 2) ℤ` works, evaluated with
  `MvPolynomial.aeval x` (the unique map `ℤ → B`).
* Every commutative ring is quantified over `Type` (universe 0), which suffices for the
  negative answer.
-/

namespace OMA.S_mo_132762

/-- The triple `(∧, P, B)` is guessable: some polynomial over `B` detects `∧` of memberships. -/
def GuessableAnd (B : Type) [CommRing B] (P : Ideal B) : Prop :=
  ∃ f : MvPolynomial (Fin 2) B, ∀ x : Fin 2 → B,
    MvPolynomial.eval x f ∈ P ↔ (x 0 ∈ P ∧ x 1 ∈ P)

/-- The triple `(∧, P, B)` is `ℤ`-guessable: some integer polynomial detects it. -/
def IntGuessableAnd (B : Type) [CommRing B] (P : Ideal B) : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℤ, ∀ x : Fin 2 → B,
    MvPolynomial.aeval x f ∈ P ↔ (x 0 ∈ P ∧ x 1 ∈ P)

theorem main :
    (¬ ∀ (B : Type) [CommRing B] (P : Ideal B), P.IsPrime → GuessableAnd B P) ∧
    (¬ ∀ (B : Type) [CommRing B] (P : Ideal B), P.IsPrime → IntGuessableAnd B P) := by
  sorry

end OMA.S_mo_132762
