import OMAStatements.S_mo_237367
import Mathlib

open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open OMA.S_mo_237367

namespace OMA.P_mo_237367

private theorem clock_tail (a : ℝ≥0) :
    clockMeasure (Ioi a) = ENNReal.ofReal (Real.exp (-(a : ℝ))) := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have preimage : Real.toNNReal ⁻¹' Ioi a = Ioi (a : ℝ) := by
    ext x
    exact Real.lt_toNNReal_iff_coe_lt
  rw [clockMeasure, Measure.map_apply measurable_real_toNNReal measurableSet_Ioi, preimage]
  calc
    expMeasure 1 (Ioi (a : ℝ)) = ENNReal.ofReal ((expMeasure 1).real (Ioi (a : ℝ))) :=
      (ofReal_measureReal (measure_ne_top _ _)).symm
    _ = ENNReal.ofReal (Real.exp (-(a : ℝ))) := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
      simp only [cdf_expMeasure_eq zero_lt_one, if_pos a.coe_nonneg, one_mul, sub_sub_cancel]

end OMA.P_mo_237367

open OMA.P_mo_237367

theorem OMA.solution : type_of% @OMA.S_mo_237367.main := by
  intro Ω hΩ θ
  refine ⟨Prod.snd, measurable_snd, ?_, fun _ _ _ ↦ rfl⟩
  intro μ hμ
  letI : IsProbabilityMeasure μ := hμ
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure clockMeasure := by
    unfold clockMeasure
    exact Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable
  refine ⟨indepFun_prod (X := id) (Y := id) measurable_id measurable_id, ?_⟩
  intro a
  change (μ.prod clockMeasure) (Prod.snd ⁻¹' Ioi a) = _
  rw [← Measure.map_apply measurable_snd measurableSet_Ioi, Measure.map_snd_prod,
    measure_univ, one_smul]
  exact clock_tail a
