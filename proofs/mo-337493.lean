import OMAStatements.S_mo_337493
import Mathlib

open scoped ContDiff
open OMA.S_mo_337493

theorem OMA.solution : type_of% @OMA.S_mo_337493.main := by
  intro U curve orientation hU hcurve hregular horientation
  let v := tangent curve
  have hderiv : ContDiffOn ℝ ∞ (fderiv ℝ curve) U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hcurve).2
  have hv : ContDiffOn ℝ ∞ v U :=
    hderiv.clm_apply (contDiffOn_const (c := ((1, 0) : ℝ × ℝ)))
  have hnz (q : ℝ × ℝ) (hq : q ∈ U) : ‖v q‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (hregular q hq)
  let e₁ : ℝ × ℝ → ℂ := fun q => ‖v q‖⁻¹ • v q
  let e₂ : ℝ × ℝ → ℂ := fun q => orientation • (Complex.I * e₁ q)
  have hsmooth₁ : ContDiffOn ℝ ∞ e₁ U :=
    ((hv.norm ℝ hregular).inv hnz).smul hv
  have hsmooth₂ : ContDiffOn ℝ ∞ e₂ U :=
    (contDiffOn_const (c := orientation)).smul
      ((contDiffOn_const (c := Complex.I)).mul hsmooth₁)
  have hsign : ‖orientation‖ = 1 := by
    rcases horientation with h | h <;> simp [h]
  have hscale (q : ℝ × ℝ) (hq : q ∈ U) : ‖v q‖ • e₁ q = v q := by
    change ‖v q‖ • (‖v q‖⁻¹ • v q) = v q
    rw [smul_smul, mul_inv_cancel₀ (hnz q hq), one_smul]
  refine ⟨e₁, e₂, hsmooth₁, hsmooth₂, ?_, ?_⟩
  · intro q hq
    have hunit : ‖e₁ q‖ = 1 := by
      change ‖‖v q‖⁻¹ • v q‖ = 1
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (hnz q hq)]
    refine ⟨hunit, ?_, ?_, hscale q hq, rfl⟩
    · simp [e₂, hsign, hunit]
    · have hperp : inner ℝ (e₁ q) (Complex.I * e₁ q) = 0 := by
        rw [Complex.inner, mul_assoc, Complex.mul_conj]
        simp [Complex.mul_re]
      change inner ℝ (e₁ q) (orientation • (Complex.I * e₁ q)) = 0
      rw [real_inner_smul_right, hperp, mul_zero]
  · intro f₁ f₂ hframe
    have hfirst : Set.EqOn f₁ e₁ U := by
      intro q hq
      apply smul_right_injective ℂ (hnz q hq)
      exact (hframe q hq).2.2.2.1.trans (hscale q hq).symm
    refine ⟨hfirst, ?_⟩
    intro q hq
    calc
      f₂ q = orientation • (Complex.I * f₁ q) := (hframe q hq).2.2.2.2
      _ = e₂ q := by rw [hfirst hq]
