import OMAStatements.S_mo_283633
import Mathlib

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_283633

namespace OMA.P_mo_283633

universe u

private def identityBimonad : Bimonad (Type u) where
  toFunctor := 𝟭 (Type u)
  η := 𝟙 (𝟭 (Type u))
  μ := 𝟙 (𝟭 (Type u))
  ε := 𝟙 (𝟭 (Type u))
  δ := 𝟙 (𝟭 (Type u))
  assoc _ := rfl
  left_unit _ := rfl
  right_unit _ := rfl
  coassoc _ := rfl
  left_counit _ := rfl
  right_counit _ := rfl
  distributive := 𝟙 _
  distributive_unit _ := rfl
  distributive_counit _ := rfl
  distributive_mul _ := rfl
  distributive_comul _ := rfl
  unit_counit _ := rfl
  mul_counit _ := rfl
  unit_comul _ := rfl
  mul_comul _ := rfl

end OMA.P_mo_283633

open OMA.P_mo_283633

theorem OMA.solution : type_of% @OMA.S_mo_283633.main := by
  refine ⟨identityBimonad, ?_, ?_, ?_, ?_⟩
  · change PreservesFiniteLimits (𝟭 _)
    infer_instance
  · change PreservesFiniteColimits (𝟭 _)
    infer_instance
  · change PreservesLimitsOfShape WalkingParallelPair (𝟭 _)
    infer_instance
  · change PreservesLimitsOfShape WalkingParallelPair (𝟭 _)
    infer_instance
