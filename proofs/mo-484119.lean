import OMAStatements.S_mo_484119
import Mathlib

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_484119.main := by
  intro C _ D _ _ _ S T _ _ F m _ _ _
  obtain ⟨κ, hκ, hPresentable⟩ := IsLocallyPresentable.exists_cardinal C
  letI := hκ
  letI := hPresentable
  letI : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink.{0, 0} C
  -- Forgetting after applying the lax morphism agrees with applying the base functor
  -- after forgetting. The two forgetful functors create these colimits.
  letI : PreservesColimitsOfShape WalkingReflexivePair (m.algebraFunctor ⋙ T.forget) := by
    change PreservesColimitsOfShape WalkingReflexivePair (S.forget ⋙ F)
    infer_instance
  exact preservesColimitsOfShape_of_reflects_of_preserves m.algebraFunctor T.forget
