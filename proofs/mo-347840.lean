import OMAStatements.S_mo_347840
import Mathlib

namespace OMA.P_mo_347840

private theorem proper_precomp_of_section {A B X : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [T2Space X]
    (f : C(A, B)) (s : C(B, A)) (hs : Function.RightInverse s f) :
    IsProperMap (fun g : C(B, X) => g.comp f) := by
  have hcomp : (fun g : C(A, X) => g.comp s) ∘ (fun g : C(B, X) => g.comp f) = id := by
    funext g
    ext x
    change g (f (s x)) = g x
    rw [hs x]
  exact isProperMap_of_comp_of_t2 (ContinuousMap.continuous_precomp f)
    (ContinuousMap.continuous_precomp s) (hcomp.symm ▸ isProperMap_id)

end OMA.P_mo_347840

theorem OMA.solution : type_of% @OMA.S_mo_347840.main := by
  let s : C(ℝ, ℝ × ℝ) := (ContinuousMap.id ℝ).prodMk (ContinuousMap.const ℝ 0)
  have hB : ¬ DiscreteTopology ℝ := by
    intro h
    letI := h
    exact not_isOpen_singleton (0 : ℝ) (isOpen_discrete _)
  have hA : ¬ DiscreteTopology (ℝ × ℝ) := by
    intro h
    letI := h
    exact not_isOpen_singleton (0 : ℝ × ℝ) (isOpen_discrete _)
  refine ⟨ℝ × ℝ, ℝ, inferInstance, inferInstance, ?_⟩
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, hA, hB, ContinuousMap.fst, ?_⟩
  intro X _ _ _ K hK
  exact (OMA.P_mo_347840.proper_precomp_of_section ContinuousMap.fst s
    fun _ => rfl).isCompact_preimage hK
