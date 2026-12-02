import OMAStatements.S_mo_121495
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_121495.main := by
  intro d hd
  let i : Fin d := ⟨0, by omega⟩
  let coord : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let f : (Fin d → ℝ) → ℝ := fun x => 1 + expNegInvGlue (coord x)
  refine ⟨ℝ, inferInstance, gaussianReal 0 1, fun x ω => ω * f x, inferInstance, ?_, ?_⟩
  · constructor
    intro I
    let L : ℝ →L[ℝ] (I → ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight fun j : I => f j
    change HasGaussianLaw (⇑L) (gaussianReal 0 1)
    exact IsGaussian.hasGaussianLaw
  · haveI : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    filter_upwards [(gaussianReal 0 1).ae_ne (0 : ℝ)] with ω hω
    refine ⟨contDiff_const.mul
      (contDiff_const.add (expNegInvGlue.contDiff.comp coord.contDiff)), ?_⟩
    intro h
    let line : ℝ →L[ℝ] (Fin d → ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight fun _ => 1
    have hLine : AnalyticAt ℝ (fun t : ℝ => ω * (1 + expNegInvGlue t)) 0 := by
      have hc := (h (line 0) (Set.mem_univ _)).comp (line.analyticAt 0)
      convert hc using 1
      funext t
      change ω * (1 + expNegInvGlue t) = ω * (1 + expNegInvGlue (t * 1))
      rw [mul_one]
    apply expNegInvGlue.not_analyticAt_zero
    have ha := ((analyticAt_const (v := ω⁻¹)).mul hLine).sub
      (analyticAt_const (v := (1 : ℝ)))
    change AnalyticAt ℝ (fun t : ℝ => ω⁻¹ * (ω * (1 + expNegInvGlue t)) - 1) 0 at ha
    simpa only [← mul_assoc, inv_mul_cancel₀ hω, one_mul, add_sub_cancel_left] using ha
