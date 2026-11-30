import OMAStatements.S_mo_424
import Mathlib

namespace OMA.P_mo_424

theorem finite_of_profinite_action (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (X : Type*) [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    [MulAction.IsPretransitive G X] : Finite X := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨a⟩⟩
  · infer_instance
  · have hopen : IsOpen (MulAction.stabilizer G a : Set G) := stabilizer_isOpen G a
    have hfin : Finite (G ⧸ MulAction.stabilizer G a) :=
      Subgroup.quotient_finite_of_isOpen _ hopen
    have horb : Finite (MulAction.orbit G a) :=
      Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G a).symm
    have huniv : MulAction.orbit G a = Set.univ := MulAction.orbit_eq_univ G a
    have : Finite (Set.univ : Set X) := huniv ▸ horb
    exact Set.finite_univ_iff.mp (Set.toFinite _)

end OMA.P_mo_424

theorem OMA.solution : type_of% @OMA.S_mo_424.main := by
  intro G _ _ _ _ _ _ X _ _ _ _ _
  have hX : Finite X := OMA.P_mo_424.finite_of_profinite_action G X
  exact ⟨hX, fun g a => Set.toFinite _⟩
