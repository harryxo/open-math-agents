import Mathlib

/-!
# Distance from the canonical embedding of a Banach space to a surjection

Source: https://mathoverflow.net/questions/20351

The source asks whether every surjection from a Banach space into the
continuous functions on its weak-star dual unit ball has operator-norm
distance strictly greater than 1 from the natural embedding.

Formalization notes
* The scalar field is real or complex, expressed by `RCLike`.
* The domain is complete in its norm. The dual ball uses the operator
  norm for membership and the weak-star topology for continuity.
* The natural embedding takes a vector to its evaluation function on
  that ball. The space of scalar-valued continuous functions has the
  supremum norm.
* The surjection is a continuous linear operator, as required to take
  an operator norm.
-/

namespace OMA.S_mo_20351

open Set

variable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

abbrev DualBall :=
  ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1)

noncomputable instance : CompactSpace (DualBall 𝕜 E) := by
  letI : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) 1)

noncomputable def evaluation : E →L[𝕜] C(DualBall 𝕜 E, 𝕜) := by
  let F : E →ₗ[𝕜] C(DualBall 𝕜 E, 𝕜) :=
    { toFun := fun x =>
        ⟨fun φ => φ.1 x, (WeakDual.eval_continuous x).comp continuous_subtype_val⟩
      map_add' := by
        intro x y
        apply ContinuousMap.ext
        intro φ
        exact map_add φ.1.toStrongDual x y
      map_smul' := by
        intro a x
        apply ContinuousMap.ext
        intro φ
        exact map_smul φ.1.toStrongDual a x }
  refine F.mkContinuous 1 (fun x => (ContinuousMap.norm_le (F x) (by positivity)).2 ?_)
  intro φ
  have hφ : ‖φ.1.toStrongDual‖ ≤ 1 := mem_closedBall_zero_iff.mp φ.2
  exact (φ.1.toStrongDual.le_opNorm x).trans (mul_le_mul_of_nonneg_right hφ (norm_nonneg x))

theorem main :
    ∀ (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      [CompleteSpace E] (π : E →L[𝕜] C(DualBall 𝕜 E, 𝕜)),
      Function.Surjective π → 1 < ‖π - evaluation 𝕜 E‖ := by
  sorry

end OMA.S_mo_20351
