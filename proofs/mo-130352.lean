import OMAStatements.S_mo_130352
import Mathlib

namespace OMA.P_mo_130352

open MeasureTheory Set
open scoped ENNReal

private noncomputable abbrev unitMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

/-- The positive part of w minus the logistic quantile of u. -/
private noncomputable def positivePart (w u : ℝ) : ℝ :=
  max 0 (w - Real.log (u / (1 - u)))

private theorem positivePart_nonneg (w u : ℝ) : 0 ≤ positivePart w u :=
  le_max_left _ _

private theorem measurable_positivePart (w : ℝ) : Measurable (positivePart w) := by
  unfold positivePart
  fun_prop

private theorem tail_iff {w t u : ℝ} (ht : 0 < t) (hu : u ∈ Ioo (0 : ℝ) 1) :
    t < positivePart w u ↔ u < 1 / (1 + Real.exp (t - w)) := by
  have hd : 0 < 1 - u := sub_pos.mpr hu.2
  rw [positivePart, lt_max_iff, or_iff_right ht.not_gt, lt_sub_comm,
    Real.log_lt_iff_lt_exp (div_pos hu.1 hd), div_lt_iff₀ hd,
    show w - t = -(t - w) by ring, Real.exp_neg, inv_mul_eq_div,
    lt_div_iff₀ (Real.exp_pos (t - w)),
    lt_div_iff₀ (by positivity : 0 < 1 + Real.exp (t - w))]
  constructor <;> intro h <;> nlinarith only [h]

private theorem tail_measure (w : ℝ) {t : ℝ} (ht : 0 < t) :
    unitMeasure {u : ℝ | t < positivePart w u} =
      ENNReal.ofReal (1 / (1 + Real.exp (t - w))) := by
  let c : ℝ := 1 / (1 + Real.exp (t - w))
  have hc : c < 1 := (div_lt_iff₀ (by positivity)).2 (by simp [Real.exp_pos])
  have hs : MeasurableSet {u : ℝ | t < positivePart w u} :=
    measurableSet_lt measurable_const (measurable_positivePart w)
  have heq : {u : ℝ | t < positivePart w u} ∩ Ioo 0 1 = Ioo 0 c := by
    ext u
    constructor
    · rintro ⟨hu, huI⟩
      exact ⟨huI.1, (tail_iff ht huI).mp hu⟩
    · intro hu
      have huI : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hc⟩
      exact ⟨(tail_iff ht huI).mpr hu.2, huI⟩
  rw [unitMeasure, Measure.restrict_apply hs, heq, Real.volume_Ioo, sub_zero]

private noncomputable def weight (p w t : ℝ) : ℝ :=
  p * (t ^ (p - 1) / (1 + Real.exp (t - w)))

private theorem weight_nonneg {p t : ℝ} (hp : 0 ≤ p) (w : ℝ) (ht : 0 < t) :
    0 ≤ weight p w t := by
  unfold weight
  positivity

private theorem ae_weight_nonneg {p : ℝ} (hp : 0 ≤ p) (w : ℝ) :
    0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] weight p w := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact weight_nonneg hp w ht

private theorem integrable_weight {p : ℝ} (hp : 0 < p) (w : ℝ) :
    IntegrableOn (weight p w) (Ioi 0) := by
  have hdom := (Real.GammaIntegral_convergent hp).integrable.const_mul (p * Real.exp w)
  have hm : Measurable (weight p w) := by
    unfold weight
    fun_prop
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  calc
    ‖weight p w t‖ = p * (t ^ (p - 1) / (1 + Real.exp (t - w))) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg hp.le w ht'), weight]
    _ ≤ p * (t ^ (p - 1) / Real.exp (t - w)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
          (le_add_of_nonneg_left zero_le_one)) hp.le
    _ = (p * Real.exp w) * (Real.exp (-t) * t ^ (p - 1)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_sub, show w - t = w + (-t) by ring,
        Real.exp_add]
      ring

private theorem moment_lintegral {p : ℝ} (hp : 0 < p) (w : ℝ) :
    (∫⁻ u, ENNReal.ofReal (positivePart w u ^ p) ∂unitMeasure) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (weight p w t) := by
  have hlocal : ∀ t > (0 : ℝ), IntervalIntegrable (fun x : ℝ => p * x ^ (p - 1)) volume 0 t :=
    fun t _ => (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul p
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ p * t ^ (p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hp.le (Real.rpow_nonneg (le_of_lt ht) _)
  calc
    _ = ∫⁻ u, ENNReal.ofReal (∫ t in 0..positivePart w u, p * t ^ (p - 1)) ∂unitMeasure := by
      refine lintegral_congr fun u => ?_
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < p - 1)),
        show p - 1 + 1 = p by ring, Real.zero_rpow hp.ne', sub_zero]
      congr 1
      field_simp
    _ = ∫⁻ t in Ioi (0 : ℝ), unitMeasure {u : ℝ | t < positivePart w u} *
          ENNReal.ofReal (p * t ^ (p - 1)) :=
      lintegral_comp_eq_lintegral_meas_lt_mul unitMeasure
        (Filter.Eventually.of_forall (positivePart_nonneg w))
        (measurable_positivePart w).aemeasurable hlocal hnonneg
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [tail_measure w ht, ← ENNReal.ofReal_mul (by positivity), weight]
      congr 1
      ring

private theorem moment_data {p : ℝ} (hp : 0 < p) (w : ℝ) :
    MemLp (positivePart w) (ENNReal.ofReal p) unitMeasure ∧
      (∫ u, positivePart w u ^ p ∂unitMeasure) = ∫ t in Ioi (0 : ℝ), weight p w t := by
  have hpos : 0 ≤ᵐ[unitMeasure] fun u => positivePart w u ^ p :=
    Filter.Eventually.of_forall fun u => Real.rpow_nonneg (positivePart_nonneg w u) _
  have hweight := ae_weight_nonneg hp.le w
  have hwInt := (integrable_weight hp w).integrable
  have hlin := moment_lintegral hp w
  have huInt : Integrable (fun u => positivePart w u ^ p) unitMeasure := by
    refine ⟨((measurable_positivePart w).pow_const p).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hpos).2 ?_⟩
    rw [hlin]
    exact (hasFiniteIntegral_iff_ofReal hweight).1 hwInt.2
  constructor
  · apply (integrable_norm_rpow_iff (measurable_positivePart w).aestronglyMeasurable
      (by simp [hp]) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs,
      abs_of_nonneg (positivePart_nonneg _ _)] using huInt
  · rw [← ofReal_integral_eq_lintegral_ofReal huInt hpos,
      ← ofReal_integral_eq_lintegral_ofReal hwInt hweight] at hlin
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg_of_ae hpos) (integral_nonneg_of_ae hweight)).mp hlin

private theorem root_eq_norm {p : ℝ} (hp : 0 < p) (w : ℝ) :
    OMA.S_mo_130352.negPolylogExp p w ^ (1 / p) =
      (Real.Gamma (p + 1))⁻¹ ^ p⁻¹ * lpNorm (positivePart w) (ENNReal.ofReal p) unitMeasure := by
  have hfactor : OMA.S_mo_130352.negPolylogExp p w =
      (Real.Gamma (p + 1))⁻¹ * ∫ t in Ioi (0 : ℝ), weight p w t := by
    simp only [OMA.S_mo_130352.negPolylogExp, weight, integral_const_mul,
      Real.Gamma_add_one hp.ne']
    have hgamma := (Real.Gamma_pos_of_pos hp).ne'
    field_simp
  have habs : (fun u => ‖positivePart w u‖ ^ p) = (fun u => positivePart w u ^ p) := by
    funext u
    rw [Real.norm_eq_abs, abs_of_nonneg (positivePart_nonneg w u)]
  have hg := Real.Gamma_pos_of_pos (show 0 < p + 1 by linarith)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hp]) ENNReal.ofReal_ne_top
      (measurable_positivePart w).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, habs, (moment_data hp w).2, hfactor, one_div,
    Real.mul_rpow (inv_nonneg.mpr hg.le) (integral_nonneg_of_ae (ae_weight_nonneg hp.le w))]

private theorem convex_norm {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun w : ℝ => lpNorm (positivePart w) (ENNReal.ofReal p) unitMeasure) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let g : ℝ → ℝ := a • positivePart x + b • positivePart y
  have hx := ((moment_data hp0 x).1).const_smul a
  have hy := ((moment_data hp0 y).1).const_smul b
  have hg : MemLp g (ENNReal.ofReal p) unitMeasure := hx.add hy
  change lpNorm (positivePart (a * x + b * y)) (ENNReal.ofReal p) unitMeasure ≤ _
  calc
    _ ≤ lpNorm g (ENNReal.ofReal p) unitMeasure := by
      refine lpNorm_mono_real hg fun u => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (positivePart_nonneg _ _)]
      change max 0 (a * x + b * y - Real.log (u / (1 - u))) ≤
        a * positivePart x u + b * positivePart y u
      refine max_le (add_nonneg (mul_nonneg ha (positivePart_nonneg x u))
        (mul_nonneg hb (positivePart_nonneg y u))) ?_
      calc
        _ = a * (x - Real.log (u / (1 - u))) + b * (y - Real.log (u / (1 - u))) := by
          linear_combination Real.log (u / (1 - u)) * hab
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ ≤ _ := by
      have h := lpNorm_add_le hx (g := b • positivePart y) hp1
      simpa only [g, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg ha,
        abs_of_nonneg hb, smul_eq_mul] using h

theorem result : ∀ p : ℝ, 1 ≤ p →
    ConvexOn ℝ univ (fun w : ℝ => OMA.S_mo_130352.negPolylogExp p w ^ (1 / p)) := by
  intro p hp
  have hp0 : 0 < p := by linarith
  have heq : (fun w : ℝ => OMA.S_mo_130352.negPolylogExp p w ^ (1 / p)) =
      fun w => ((Real.Gamma (p + 1))⁻¹ ^ p⁻¹) •
        lpNorm (positivePart w) (ENNReal.ofReal p) unitMeasure :=
    funext fun w => root_eq_norm hp0 w
  rw [heq]
  have hg := Real.Gamma_pos_of_pos (show 0 < p + 1 by linarith)
  exact (convex_norm hp).smul (by positivity)

end OMA.P_mo_130352

theorem OMA.solution : type_of% @OMA.S_mo_130352.main := by
  exact OMA.P_mo_130352.result
