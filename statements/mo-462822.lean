import Mathlib

/-!
# Prescribing the cokernels on the abelianization and the center

Source: https://mathoverflow.net/questions/462822
Credit: @harryxo

Christopher-Lloyd Simon asks in QA2 whether one can construct a group `G` with an
automorphism `e` such that the cokernel of its induced automorphism minus the
identity on `G`'s abelianization is any prescribed torsion abelian group, and the
corresponding cokernel on its center is any prescribed abelian group.

Formalization notes:
* `MulEquiv.abelianizationCongr` and `Subgroup.centerCongr` are the two induced
  automorphisms. In multiplicative notation, the difference from the identity
  sends `x` to `e x / x`. The cokernel is the quotient by the range of that map.
* Both prescribed groups are universally quantified, and the same group and
  automorphism must realize both multiplicative isomorphisms. `IsMulTorsion`
  says every element of the first group has finite order.
* `main` is the unrestricted existence question in QA2. A disproof would give
  prescribed groups for which no group and automorphism realize both cokernels.
-/

open scoped IsMulCommutative

namespace OMA.S_mo_462822

universe u

/-- The difference of an automorphism of an abelian group and the identity. -/
def difference {G : Type*} [Group G] [IsMulCommutative G] (e : G ≃* G) : G →* G :=
  e.toMonoidHom / MonoidHom.id G

theorem main : ∀ (T C : Type u) [CommGroup T] [CommGroup C], IsMulTorsion T →
    ∃ (G : Type u) (_ : Group G) (e : G ≃* G),
      Nonempty (Abelianization G ⧸ (difference e.abelianizationCongr).range ≃* T) ∧
      Nonempty (Subgroup.center G ⧸ (difference (Subgroup.centerCongr e)).range ≃* C) := by
  sorry

end OMA.S_mo_462822
