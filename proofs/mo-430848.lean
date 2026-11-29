import OMAStatements.S_mo_430848
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_430848

private noncomputable def spectrumOfCoproduct (A B : CommRingCat) :
    LimitCone (pair (Spec A) (Spec B)) := by
  let c := CommRingCat.coproductCocone A B
  refine ⟨BinaryFan.mk (Spec.map c.inl) (Spec.map c.inr), ?_⟩
  exact mapIsLimitOfPreservesOfIsLimit Scheme.Spec c.inl.op c.inr.op
    (BinaryCofan.IsColimit.op (CommRingCat.coproductCoconeIsColimit A B))

end OMA.P_mo_430848

open OMA.P_mo_430848

theorem OMA.solution : type_of% @OMA.S_mo_430848.main := by
  intro A B
  let c := spectrumOfCoproduct A B
  let e := (limit.isoLimitCone c).symm
  refine ⟨e, e ≪≫ prod.braiding (Spec A) (Spec B), ?_, ?_, rfl⟩
  · exact limit.isoLimitCone_inv_π c ⟨WalkingPair.left⟩
  · exact limit.isoLimitCone_inv_π c ⟨WalkingPair.right⟩
