import Mathlib

/-!
# A quotient criterion for ideals maximal among those avoiding a given ideal

Source: https://mathoverflow.net/questions/294690

The question asks for an equivalent condition for a nonzero ideal I of a
commutative ring to have a unique ideal J maximal among those that omit I.

Formalization notes:
* Avoiding I means failure of the inclusion I ≤ J. Maximality means every
  ideal strictly above J contains I.
* The equivalent condition is that there is a unique J for which the image of
  I in R/J is a simple essential ideal. Simplicity means the image is an atom
  in the lattice of ideals. Essentiality means it meets every nonzero ideal
  nontrivially.
-/

namespace OMA.S_mo_294690

theorem main : ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊥ →
    ((∃! J : Ideal R, ¬ I ≤ J ∧ ∀ K : Ideal R, J < K → I ≤ K) ↔
      ∃! J : Ideal R,
        IsAtom (I.map (Ideal.Quotient.mk J)) ∧
          ∀ L : Ideal (R ⧸ J), L ≠ ⊥ → ¬ Disjoint (I.map (Ideal.Quotient.mk J)) L) := by
  sorry

end OMA.S_mo_294690
