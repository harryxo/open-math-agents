import OMAStatements.S_mo_103199
import Mathlib

open MeasureTheory Set
open scoped ENNReal

namespace OMA.P_mo_103199

open OMA.S_mo_103199

private theorem tailIntegrable {τ : ℝ} (hτ : 0 < τ) (f : Density) :
    Integrable f.val (volume.restrict (Ioi τ)) :=
  f.property.1.mono_set (fun _ hx => hτ.trans hx)

private noncomputable def tailClass {τ : ℝ} (hτ : 0 < τ) (f : Density) :
    Lp ℝ 1 (volume.restrict (Ioi τ)) :=
  (tailIntegrable hτ f).toL1 f.val

private theorem tailClass_dist {τ : ℝ} (hτ : 0 < τ) (f g : Density) :
    dist (tailClass hτ f) (tailClass hτ g) = partialVariation τ f g := by
  have hfg := (tailIntegrable hτ f).sub (tailIntegrable hτ g)
  rw [dist_eq_norm, tailClass, tailClass, ← Integrable.toL1_sub,
    Integrable.norm_toL1_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hfg.aestronglyMeasurable]
  rfl

private noncomputable def uniformDensity (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    Density := by
  let f : ℝ → ℝ := (Ioc a b).indicator (fun _ => (b - a)⁻¹)
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans_lt hx.1
  have hm : volume.restrict (Ioi (0 : ℝ)) (Ioc a b) = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub, Real.volume_Ioc]
  refine ⟨f, ?_, ?_, ?_⟩
  · change Integrable f (volume.restrict (Ioi (0 : ℝ)))
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [hm]; exact ENNReal.ofReal_ne_top))
  · exact Filter.Eventually.of_forall (indicator_nonneg
      (fun _ _ => inv_nonneg.mpr (sub_nonneg.mpr hab.le)))
  · change (∫ x, (Ioc a b).indicator (fun _ => (b - a)⁻¹) x
      ∂(volume.restrict (Ioi (0 : ℝ)))) = 1
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
      measureReal_def, hm, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
      mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne')]

private theorem uniformDensity_apply {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (x : ℝ) :
    (uniformDensity a b ha hab).val x = (Ioc a b).indicator (fun _ => (b - a)⁻¹) x := rfl

private theorem zero_tail_pair {τ : ℝ} (hτ : 0 < τ) :
    ∃ f g : Density, ¬ (f.val =ᵐ[volume.restrict (Ioi (0 : ℝ))] g.val) ∧
      partialVariation τ f g = 0 := by
  have hmid : 0 < τ / 2 := by linarith
  have hupper : τ / 2 < τ := by linarith
  refine ⟨uniformDensity 0 (τ / 2) le_rfl hmid,
    uniformDensity (τ / 2) τ hmid.le hupper, ?_, ?_⟩
  · intro heq
    have hsub : Ioc 0 (τ / 2) ⊆ Ioi 0 := fun _ hx => hx.1
    have heq' := ae_mono (Measure.restrict_mono hsub
      (le_rfl : (volume : Measure ℝ) ≤ volume)) heq
    have hfalse : ∀ᵐ x ∂(volume.restrict (Ioc 0 (τ / 2))), False := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, heq'] with x hx he
      have hx' : x ∉ Ioc (τ / 2) τ := fun h => (not_lt_of_ge hx.2) h.1
      rw [uniformDensity_apply, uniformDensity_apply, indicator_of_mem hx,
        indicator_of_notMem hx'] at he
      exact (inv_ne_zero (sub_ne_zero.mpr hmid.ne')) he
    have hz : volume (Ioc 0 (τ / 2)) = 0 := by
      rw [ae_iff] at hfalse
      simpa only [not_false_eq_true, setOf_true, Measure.restrict_apply_univ] using hfalse
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hz
    linarith
  · unfold partialVariation
    have hz : (fun x => |(uniformDensity 0 (τ / 2) le_rfl hmid).val x -
        (uniformDensity (τ / 2) τ hmid.le hupper).val x|) =ᵐ[volume.restrict (Ioi τ)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx₁ : x ∉ Ioc 0 (τ / 2) := fun h => (not_lt_of_ge h.2) (hupper.trans hx)
      have hx₂ : x ∉ Ioc (τ / 2) τ := fun h => (not_lt_of_ge h.2) hx
      simp [uniformDensity_apply, indicator_of_notMem hx₁, indicator_of_notMem hx₂]
    rw [integral_congr_ae hz, integral_zero]

end OMA.P_mo_103199

open OMA.P_mo_103199

theorem OMA.solution : type_of% @OMA.S_mo_103199.main := by
  intro τ hτ
  refine ⟨⟨tailClass hτ, fun f => (tailIntegrable hτ f).coeFn_toL1,
    tailClass_dist hτ⟩, zero_tail_pair hτ⟩
