import OMAStatements.S_mo_350314
import Mathlib

namespace OMA.P_mo_350314

open MeasureTheory

private theorem second_mul_first_le_third {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (r : Ω → ℝ)
    (hr : ∀ x, 0 ≤ r x) (h1 : Integrable r μ)
    (h2 : Integrable (fun x => r x ^ 2) μ) (h3 : Integrable (fun x => r x ^ 3) μ) :
    (∫ x, r x ^ 2 ∂μ) * (∫ x, r x ∂μ) ≤ ∫ x, r x ^ 3 ∂μ := by
  -- Integrate the scalar inequality in each variable once.
  have inner (y : ℝ) (hy : 0 ≤ y) :
      (3 * (∫ x, r x ^ 2 ∂μ)) * y ≤ 2 * (∫ x, r x ^ 3 ∂μ) + y ^ 3 := by
    have bound (x : Ω) : (3 * y) * r x ^ 2 ≤ 2 * r x ^ 3 + y ^ 3 := by
      have h := mul_nonneg (sq_nonneg (y - r x))
        (add_nonneg hy (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (hr x)))
      nlinarith only [h]
    have h := integral_mono (h2.const_mul (3 * y))
      ((h3.const_mul 2).add (integrable_const (y ^ 3))) bound
    rw [integral_const_mul, integral_add' (h3.const_mul 2) (integrable_const (y ^ 3)),
      integral_const_mul] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    simpa only [mul_right_comm 3 y] using h
  have h := integral_mono (h1.const_mul (3 * (∫ x, r x ^ 2 ∂μ)))
    ((integrable_const (2 * (∫ x, r x ^ 3 ∂μ))).add h3)
    (fun x => inner (r x) (hr x))
  rw [integral_const_mul, integral_add' (integrable_const _) h3] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  nlinarith only [h]

private theorem taylor_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : Differentiable ℝ f) (M : ℝ) (hM : 0 ≤ M)
    (hD : ∀ x, ‖fderiv ℝ f x - fderiv ℝ f 0‖ ≤ M * ‖x‖) (x : E) :
    ‖f x - f 0 - fderiv ℝ f 0 x‖ ≤ M * ‖x‖ ^ 2 := by
  let g : E → ℝ := fun y => f y - fderiv ℝ f 0 y
  have hg (y : E) : HasFDerivAt g (fderiv ℝ f y - fderiv ℝ f 0) y :=
    (hf y).hasFDerivAt.sub (fderiv ℝ f 0).hasFDerivAt
  have hy (y : E) (hy : y ∈ Metric.closedBall (0 : E) ‖x‖) :
      ‖fderiv ℝ g y‖ ≤ M * ‖x‖ := by
    rw [(hg y).fderiv]
    exact (hD y).trans (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall] using hy) hM)
  have hzero : (0 : E) ∈ Metric.closedBall (0 : E) ‖x‖ := by
    simp [Metric.mem_closedBall]
  have hx : x ∈ Metric.closedBall (0 : E) ‖x‖ := by
    simp [Metric.mem_closedBall]
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hg y).differentiableAt) hy (convex_closedBall (0 : E) ‖x‖) hzero hx
  simpa [g, sub_right_comm (f x), pow_two, mul_assoc] using h

end OMA.P_mo_350314

open MeasureTheory OMA.P_mo_350314

theorem OMA.solution : type_of% @OMA.S_mo_350314.main := by
  intro n Ω m μ hμ Z f M hZ hmean hf hH i
  let E := OMA.S_mo_350314.Vector n
  let D := fderiv ℝ f
  let X : Ω → ℝ := fun ω => Z ω i
  let R : Ω → ℝ := fun ω => ‖Z ω‖
  let C : E := ∫ ω, X ω • Z ω ∂μ
  let r : Ω → ℝ := fun ω => X ω * (f (Z ω) - f 0 - D 0 (Z ω))
  let s : Ω → ℝ := fun ω => (D (Z ω) - D 0) C
  change |(∫ ω, X ω * f (Z ω) ∂μ) - (∫ ω, D (Z ω) C ∂μ)| ≤
    2 * M * ∫ ω, R ω ^ 3 ∂μ
  have hM : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans (hH 0)
  have hf' := (contDiff_succ_iff_fderiv (n := 1)).1
    (show ContDiff ℝ (1 + 1) f from hf)
  have hDD : Differentiable ℝ D := hf'.2.2.differentiable (by norm_num)
  have hD (x : E) : ‖D x - D 0‖ ≤ M * ‖x‖ := by
    simpa only [sub_zero] using
      (Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hDD y) (fun y _ => hH y)
        (convex_univ : Convex ℝ (Set.univ : Set E)) (Set.mem_univ 0) (Set.mem_univ x))
  have hX (ω : Ω) : ‖X ω‖ ≤ R ω := PiLp.norm_apply_le (Z ω) i
  have hZint : Integrable Z μ := hZ.integrable (by norm_num)
  have hR1 : Integrable R μ := hZint.norm
  have hR2 : Integrable (fun ω => R ω ^ 2) μ :=
    MemLp.integrable_norm_pow' (hZ.mono_exponent (show (2 : ENNReal) ≤ 3 by norm_num))
  have hR3 : Integrable (fun ω => R ω ^ 3) μ := hZ.integrable_norm_pow'
  have hZmeas := hZ.aestronglyMeasurable
  let coord : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
  have hXmeas : AEStronglyMeasurable X μ := coord.continuous.comp_aestronglyMeasurable hZmeas
  have hXint : Integrable X μ := coord.integrable_comp hZint
  have hXzero : (∫ ω, X ω ∂μ) = 0 := by
    change (∫ ω, coord (Z ω) ∂μ) = 0
    rw [coord.integral_comp_comm hZint, hmean, map_zero]
  have hCov (ω : Ω) : ‖X ω • Z ω‖ ≤ R ω ^ 2 := by
    rw [norm_smul, pow_two]
    exact mul_le_mul_of_nonneg_right (hX ω) (norm_nonneg _)
  have hCovInt : Integrable (fun ω => X ω • Z ω) μ :=
    hR2.mono' (hXmeas.smul hZmeas) (Filter.Eventually.of_forall hCov)
  have hC : ‖C‖ ≤ ∫ ω, R ω ^ 2 ∂μ :=
    norm_integral_le_of_norm_le hR2 (Filter.Eventually.of_forall hCov)
  have hr (ω : Ω) : ‖r ω‖ ≤ M * R ω ^ 3 := by
    calc
      ‖r ω‖ = ‖X ω‖ * ‖f (Z ω) - f 0 - D 0 (Z ω)‖ := norm_mul _ _
      _ ≤ R ω * (M * R ω ^ 2) :=
        mul_le_mul (hX ω) (taylor_bound f hf'.1 M hM hD (Z ω))
          (norm_nonneg _) (by positivity)
      _ = M * R ω ^ 3 := by ring
  have hs (ω : Ω) : ‖s ω‖ ≤ (M * ‖C‖) * R ω := by
    calc
      ‖s ω‖ ≤ ‖D (Z ω) - D 0‖ * ‖C‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * R ω * ‖C‖ := mul_le_mul_of_nonneg_right (hD (Z ω)) (norm_nonneg _)
      _ = (M * ‖C‖) * R ω := by ring
  have hrMeas : AEStronglyMeasurable r μ :=
    hXmeas.mul (((hf.continuous.comp_aestronglyMeasurable hZmeas).sub
      aestronglyMeasurable_const).sub ((D 0).continuous.comp_aestronglyMeasurable hZmeas))
  have hsMeas : AEStronglyMeasurable s μ := by
    change AEStronglyMeasurable (fun ω => (D (Z ω) - D 0) C) μ
    exact ((ContinuousLinearMap.apply ℝ ℝ C).continuous).comp_aestronglyMeasurable
      ((hDD.continuous.comp_aestronglyMeasurable hZmeas).sub aestronglyMeasurable_const)
  have hrInt : Integrable r μ := (hR3.const_mul M).mono' hrMeas (Filter.Eventually.of_forall hr)
  have hsInt : Integrable s μ :=
    (hR1.const_mul (M * ‖C‖)).mono' hsMeas (Filter.Eventually.of_forall hs)
  -- Both expectations have the same affine term at the mean.
  have hLeft :
      (∫ ω, X ω * f (Z ω) ∂μ) = (∫ ω, r ω ∂μ) + D 0 C := by
    have hsplit (ω : Ω) :
        X ω * f (Z ω) = (r ω + X ω * f 0) + D 0 (X ω • Z ω) := by
      simp only [r, map_smul, smul_eq_mul]
      ring
    have hsum : Integrable (fun ω => r ω + X ω * f 0) μ :=
      hrInt.add (hXint.mul_const (f 0))
    simp_rw [hsplit]
    rw [integral_add hsum ((D 0).integrable_comp hCovInt),
      integral_add hrInt (hXint.mul_const (f 0)), integral_mul_const, hXzero,
      (D 0).integral_comp_comm hCovInt]
    simp [C]
  have hRight :
      (∫ ω, D (Z ω) C ∂μ) = (∫ ω, s ω ∂μ) + D 0 C := by
    have hsplit (ω : Ω) : D (Z ω) C = s ω + D 0 C := by
      simp [s]
    simp_rw [hsplit]
    rw [integral_add hsInt (integrable_const _)]
    simp
  have hrBound : ‖∫ ω, r ω ∂μ‖ ≤ M * (∫ ω, R ω ^ 3 ∂μ) := by
    simpa only [integral_const_mul] using
      norm_integral_le_of_norm_le (hR3.const_mul M) (Filter.Eventually.of_forall hr)
  have hsBound : ‖∫ ω, s ω ∂μ‖ ≤ M * (∫ ω, R ω ^ 3 ∂μ) := by
    have h := norm_integral_le_of_norm_le (hR1.const_mul (M * ‖C‖))
      (Filter.Eventually.of_forall hs)
    rw [integral_const_mul, mul_assoc] at h
    have hR1nonneg : 0 ≤ (∫ ω, R ω ∂μ) := integral_nonneg (fun _ => norm_nonneg _)
    exact h.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hC hR1nonneg).trans
        (second_mul_first_le_third R (fun _ => norm_nonneg _) hR1 hR2 hR3)) hM)
  rw [hLeft, hRight, add_sub_add_right_eq_sub, ← Real.norm_eq_abs]
  calc
    _ ≤ ‖∫ ω, r ω ∂μ‖ + ‖∫ ω, s ω ∂μ‖ := norm_sub_le _ _
    _ ≤ _ := by linarith only [hrBound, hsBound]
