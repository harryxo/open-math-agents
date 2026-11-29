import Mathlib

/-!
# A pullback criterion for functions into a finite chain

Source: https://mathoverflow.net/questions/84793
Credit: @harryxo

The question asks for a criterion that characterizes pullbacks on functions into
the finite chain of colors from zero to n, for each n at least one.

`main` states that a transformation between two such function spaces is precomposition
by a unique function precisely when it preserves arbitrary suprema and finite infima
and commutes with color permutations. A disproof would give a transformation for which
this equivalence fails.

Formalization notes
* `Fin (n + 1)` is the color chain. All lattice operations on function spaces are pointwise.
  Its equivalent nested-subset encoding takes the subsets of positions at or above each
  successive threshold, from n down to one.
* The top element and binary infima express preservation of finite infima, including
  the empty infimum. `sSup` tests all sets of functions, including the empty set.
* A permutation acts by postcomposition on either function space. The source proposes
  using the operations from color symmetries. The criterion uses all color permutations.
* `X` and `Y` range over arbitrary types, so the criterion includes empty and infinite sets.
-/

namespace OMA.S_mo_84793

theorem main : ∀ (n : ℕ) (_ : 1 ≤ n) (X Y : Type*)
    (F : (X → Fin (n + 1)) → (Y → Fin (n + 1))),
    (∃! g : Y → X, ∀ f, F f = f ∘ g) ↔
    (∀ S : Set (X → Fin (n + 1)), F (sSup S) = sSup (F '' S)) ∧
    F ⊤ = ⊤ ∧
    (∀ f g, F (f ⊓ g) = F f ⊓ F g) ∧
    (∀ (σ : Equiv.Perm (Fin (n + 1))) f, F (σ ∘ f) = σ ∘ F f) := by
  sorry

end OMA.S_mo_84793
