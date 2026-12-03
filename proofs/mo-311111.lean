import OMAStatements.S_mo_311111
import Mathlib

/-!
A periodic Whitney umbrella gives an open obstruction to immersion.
Where the first coordinate of the derivative in direction 1 is nonzero,
injectivity forces the two minors using that coordinate to have no common zero.
For the chosen map those minors form a complex-valued map whose derivative
at the origin is the identity. A continuous logarithm rules out a zero-free
perturbation with sufficiently close boundary values.
-/

namespace OMA.P_mo_311111

open Set Filter Metric Topology

noncomputable section

private abbrev Differential := ℂ →L[ℝ] ℝ × ℂ

-- The real coordinate is the pivot. These are the two minors that use it.
private def minors (A : Differential) : ℂ :=
  (A 1).1 • (A Complex.I).2 - (A Complex.I).1 • (A 1).2

private theorem continuous_minors : Continuous minors := by
  unfold minors
  fun_prop

private theorem minors_ne_zero {A : Differential} (hA : Function.Injective A)
    (hp : (A 1).1 ≠ 0) : minors A ≠ 0 := by
  intro h
  have he : (A 1).1 • (A Complex.I).2 = (A Complex.I).1 • (A 1).2 :=
    sub_eq_zero.mp h
  have hd : (A 1).1 • A Complex.I = (A Complex.I).1 • A 1 := by
    apply Prod.ext
    · change (A 1).1 * (A Complex.I).1 = (A Complex.I).1 * (A 1).1
      exact mul_comm _ _
    · exact he
  rw [← A.map_smul, ← A.map_smul] at hd
  have hIm := congrArg Complex.im (hA hd)
  exact hp (by simpa [Complex.smul_im] using hIm)

private def crosscap (z : ℂ) : ℝ × ℂ :=
  (Real.sin z.re, (Real.sin z.re * Real.sin z.im : ℝ) +
    (↑(1 - Real.cos z.im : ℝ) : ℂ) * Complex.I)

private theorem crosscap_periodic : OMA.S_mo_311111.TorusPeriodic crosscap := by
  constructor
  · intro z
    simp [crosscap, Complex.add_re, Complex.add_im, Real.sin_add_two_pi]
  · intro z
    simp [crosscap, Complex.add_re, Complex.add_im, Real.sin_add_two_pi, Real.cos_add_two_pi]

private theorem crosscap_smooth : ContDiff ℝ 1 crosscap := by
  have hre : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  have hx := Real.contDiff_sin.comp hre
  have hy := Real.contDiff_sin.comp him
  have hc : ContDiff ℝ 1 (fun z : ℂ => (1 : ℝ) - Real.cos z.im) :=
    contDiff_const.sub (Real.contDiff_cos.comp him)
  have hxy := Complex.ofRealCLM.contDiff.comp (hx.mul hy)
  have hI : ContDiff ℝ 1 (fun _ : ℂ => Complex.I) := contDiff_const
  have hcy := (Complex.ofRealCLM.contDiff.comp hc).mul hI
  exact hx.prodMk (hxy.add hcy)

private theorem hasFDerivAt_sin_re (z : ℂ) :
    HasFDerivAt (fun w : ℂ => Real.sin w.re) (Real.cos z.re • Complex.reCLM) z :=
  (Real.hasDerivAt_sin z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt

private theorem hasFDerivAt_sin_im (z : ℂ) :
    HasFDerivAt (fun w : ℂ => Real.sin w.im) (Real.cos z.im • Complex.imCLM) z :=
  (Real.hasDerivAt_sin z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt

private theorem hasFDerivAt_cos_re (z : ℂ) :
    HasFDerivAt (fun w : ℂ => Real.cos w.re) (-Real.sin z.re • Complex.reCLM) z :=
  (Real.hasDerivAt_cos z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt

private theorem hasFDerivAt_cos_im (z : ℂ) :
    HasFDerivAt (fun w : ℂ => Real.cos w.im) (-Real.sin z.im • Complex.imCLM) z :=
  (Real.hasDerivAt_cos z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt

private theorem crosscap_derivative (z v : ℂ) :
    fderiv ℝ crosscap z v =
      (Real.cos z.re * v.re,
        (↑(Real.sin z.re * (Real.cos z.im * v.im) +
          Real.sin z.im * (Real.cos z.re * v.re)) : ℂ) +
          (↑(Real.sin z.im * v.im) : ℂ) * Complex.I) := by
  have hx := hasFDerivAt_sin_re z
  have hy := hasFDerivAt_sin_im z
  have hc := (hasFDerivAt_cos_im z).const_sub 1
  have hxy := Complex.ofRealCLM.hasFDerivAt.comp z (hx.mul hy)
  have hcy := (Complex.ofRealCLM.hasFDerivAt.comp z hc).mul_const Complex.I
  have hf := hx.prodMk (hxy.add hcy)
  change HasFDerivAt crosscap _ z at hf
  rw [hf.fderiv]
  simp [ContinuousLinearMap.comp_apply, mul_comm Complex.I]

private theorem minors_crosscap (z : ℂ) :
    minors (fderiv ℝ crosscap z) =
      Real.cos z.re •
        ((↑(Real.sin z.re * Real.cos z.im) : ℂ) + (↑(Real.sin z.im) : ℂ) * Complex.I) := by
  simp [minors, crosscap_derivative]

private theorem minors_crosscap_derivative :
    HasFDerivAt (fun z : ℂ => minors (fderiv ℝ crosscap z))
      (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have h₁ := Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ)
    ((hasFDerivAt_sin_re 0).mul (hasFDerivAt_cos_im 0))
  have h₂ := (Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ)
    (hasFDerivAt_sin_im 0)).mul_const Complex.I
  have h := (hasFDerivAt_cos_re 0).smul (h₁.add h₂)
  simp only [minors_crosscap]
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm Complex.I, Complex.re_add_im]

private theorem crosscap_pivot_difference (A B : Differential) :
    |(A 1).1 - (B 1).1| ≤ ‖A - B‖ := by
  calc
    |(A 1).1 - (B 1).1| = ‖((A - B) 1).1‖ := rfl
    _ ≤ ‖(A - B) 1‖ := norm_fst_le _
    _ ≤ ‖A - B‖ := by simpa using (A - B).le_opNorm (1 : ℂ)

private theorem exists_pivot_radius :
    ∃ a > (0 : ℝ), ∀ z : ℂ, ‖z‖ < a → (1 / 2 : ℝ) < (fderiv ℝ crosscap z 1).1 := by
  have h₀ : (1 / 2 : ℝ) < (fderiv ℝ crosscap 0 1).1 := by
    simp [crosscap_derivative]
    norm_num
  have hc : Continuous fun z : ℂ => (fderiv ℝ crosscap z 1).1 := by
    have h := crosscap_smooth.continuous_fderiv_apply one_ne_zero
    exact continuous_fst.comp (h.comp (continuous_id.prodMk continuous_const))
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp
    ((hc.continuousAt).eventually (lt_mem_nhds h₀))
  exact ⟨a, ha, fun z hz => hball (mem_ball_zero_iff.mpr hz)⟩

private theorem exists_linear_error_radius :
    ∃ a > (0 : ℝ), ∀ z : ℂ, ‖z‖ < a →
      ‖minors (fderiv ℝ crosscap z) - z‖ ≤ (1 / 4 : ℝ) * ‖z‖ := by
  have h := minors_crosscap_derivative.isLittleO.bound (show (0 : ℝ) < 1 / 4 by norm_num)
  have hzero : minors (fderiv ℝ crosscap 0) = 0 := by simp [minors_crosscap]
  simp only [hzero, sub_zero, ContinuousLinearMap.id_apply] at h
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨a, ha, fun z hz => hball (mem_ball_zero_iff.mpr hz)⟩

private theorem exists_minor_tolerance {r R : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ (z : ℂ), z ∈ closedBall (0 : ℂ) R →
      ∀ A : Differential, ‖A - fderiv ℝ crosscap z‖ < δ →
        ‖minors A - minors (fderiv ℝ crosscap z)‖ < r / 2 := by
  let S := fderiv ℝ crosscap '' closedBall (0 : ℂ) R
  have hSc : IsCompact S :=
    (isCompact_closedBall _ _).image (crosscap_smooth.continuous_fderiv one_ne_zero)
  obtain ⟨δ, hδ, hU⟩ := Metric.mem_uniformity_dist.mp
    (hSc.uniformContinuousAt_of_continuousAt minors (fun _ _ => continuous_minors.continuousAt)
      (Metric.dist_mem_uniformity (show 0 < r / 2 by positivity)))
  refine ⟨δ, hδ, ?_⟩
  intro z hz A hA
  have hDist : dist (fderiv ℝ crosscap z) A < δ := by
    rwa [dist_comm, dist_eq_norm]
  have h := hU hDist (mem_image_of_mem _ hz)
  change dist (minors (fderiv ℝ crosscap z)) (minors A) < r / 2 at h
  rwa [dist_comm, dist_eq_norm] at h

/-- A nonvanishing map on a disk has a continuous logarithm. If its boundary
values are closer to the identity than to zero, that logarithm would gain
one full turn around the circle, which contradicts periodicity. -/
private theorem exists_zero_of_close_on_circle {F : ℂ → ℂ} (hF : Continuous F)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hclose : ∀ z : ℂ, ‖z‖ = r → ‖F z - z‖ < r) :
    ∃ z ∈ ball (0 : ℂ) R, F z = 0 := by
  by_contra! hn
  have hR : 0 < R := hr.trans hrR
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
    have : ContractibleSpace (ball (0 : ℂ) R) :=
      (convex_ball (0 : ℂ) R).contractibleSpace ⟨0, mem_ball_self hR⟩
    exact inferInstanceAs (SimplyConnectedSpace (ball (0 : ℂ) R))
  obtain ⟨L, hLc, hL⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball hF.continuousOn
      (by rintro ⟨z, hz, hzero⟩; exact hn z hz hzero)
  let phase (t : ℝ) : ℂ := (Real.log r : ℂ) + (t : ℂ) * Complex.I
  let c (t : ℝ) : ℂ := Complex.exp (phase t)
  have hphase : Continuous phase := by dsimp [phase]; fun_prop
  have hc : Continuous c := Complex.continuous_exp.comp hphase
  have hcnorm (t : ℝ) : ‖c t‖ = r := by
    simp [c, phase, Complex.norm_exp, Complex.mul_re, Real.exp_log hr]
  have hcball (t : ℝ) : c t ∈ ball (0 : ℂ) R := by
    simpa [mem_ball, dist_zero_right, hcnorm] using hrR
  have hcnz (t : ℝ) : c t ≠ 0 := Complex.exp_ne_zero _
  let q (t : ℝ) := F (c t) / c t
  have hq : Continuous q := (hF.comp hc).div hc hcnz
  have hqslit (t : ℝ) : q t ∈ Complex.slitPlane := by
    have hnear : ‖q t - 1‖ < 1 := by
      have he : q t - 1 = (F (c t) - c t) / c t := by
        dsimp [q]
        rw [sub_div, div_self (hcnz t)]
      rw [he, norm_div, hcnorm]
      exact (div_lt_one hr).mpr (hclose _ (hcnorm t))
    simpa using Complex.mem_slitPlane_of_norm_lt_one hnear
  let J (t : ℝ) : ℂ := Complex.log (q t) + phase t
  have hJ : Continuous J :=
    (hq.clog hqslit).add hphase
  have hJexp (t : ℝ) : Complex.exp (J t) = F (c t) := by
    change Complex.exp (Complex.log (q t) + phase t) = _
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hqslit t))]
    change (F (c t) / c t) * c t = F (c t)
    exact div_mul_cancel₀ _ (hcnz t)
  let d (t : ℝ) := L (c t) - J t
  have hd : Continuous d := (hLc.comp_continuous hc hcball).sub hJ
  have hdexp (t : ℝ) : Complex.exp (d t) = 1 := by
    have hLt : Complex.exp (L (c t)) = F (c t) := hL (hcball t)
    change Complex.exp (L (c t) - J t) = 1
    rw [Complex.exp_sub, hJexp, hLt]
    exact div_self (hn _ (hcball t))
  let D (t : ℝ) : (Complex.exp ⁻¹' ({0}ᶜ : Set ℂ)) :=
    ⟨d t, by simp [Complex.exp_ne_zero]⟩
  have hD : Continuous D := hd.subtype_mk _
  have hconst := Complex.isCoveringMapOn_exp.isCoveringMap_restrictPreimage.const_of_comp hD
    (fun a b => Subtype.ext ((hdexp a).trans (hdexp b).symm)) (2 * Real.pi) 0
  have hde : d (2 * Real.pi) = d 0 := congrArg Subtype.val hconst
  have hp : phase (2 * Real.pi) = phase 0 + 2 * (Real.pi : ℂ) * Complex.I := by
    simp [phase]
  have hperiod : c (2 * Real.pi) = c 0 := by
    simp [c, hp, Complex.exp_add, Complex.exp_two_pi_mul_I]
  have hqperiod : q (2 * Real.pi) = q 0 := by simp [q, hperiod]
  have him := congrArg Complex.im hde
  simp [d, J, hperiod, hqperiod, Complex.mul_im, phase] at him


end

end OMA.P_mo_311111

open OMA.P_mo_311111 in
theorem OMA.solution : type_of% @OMA.S_mo_311111.main := by
  intro hdense
  obtain ⟨a, ha, hpivot⟩ := exists_pivot_radius
  obtain ⟨b, hb, hlinear⟩ := exists_linear_error_radius
  let r := min a b / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hra : 2 * r < a := by
    dsimp [r]
    linarith [min_le_left a b]
  have hrb : 2 * r < b := by
    dsimp [r]
    linarith [min_le_right a b]
  obtain ⟨δ, hδ, hminor⟩ := exists_minor_tolerance (R := 2 * r) hr
  let ε := min δ (1 / 4 : ℝ)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨g, _, hg, hginj, hgc⟩ := hdense crosscap crosscap_periodic crosscap_smooth ε hε
  let F (z : ℂ) := minors (fderiv ℝ g z)
  have hF : Continuous F := continuous_minors.comp (hg.continuous_fderiv one_ne_zero)
  have hFclose (z : ℂ) (hz : ‖z‖ = r) : ‖F z - z‖ < r := by
    have hB : z ∈ Metric.closedBall (0 : ℂ) (2 * r) :=
      mem_closedBall_zero_iff.mpr (by rw [hz]; linarith)
    have hδz : ‖fderiv ℝ g z - fderiv ℝ crosscap z‖ < δ :=
      (hgc z).2.trans_le (min_le_left _ _)
    have hM := hminor z hB (fderiv ℝ g z) hδz
    have hL := hlinear z (show ‖z‖ < b by rw [hz]; linarith)
    rw [hz] at hL
    calc
      ‖F z - z‖ = ‖(F z - minors (fderiv ℝ crosscap z)) +
          (minors (fderiv ℝ crosscap z) - z)‖ := by abel_nf
      _ ≤ ‖F z - minors (fderiv ℝ crosscap z)‖ +
          ‖minors (fderiv ℝ crosscap z) - z‖ := norm_add_le _ _
      _ < r := by
        change ‖F z - minors (fderiv ℝ crosscap z)‖ < r / 2 at hM
        linarith
  have hR : r < 2 * r := by linarith
  obtain ⟨z, hz, hzero⟩ := exists_zero_of_close_on_circle hF hr hR hFclose
  have hp := hpivot z ((mem_ball_zero_iff.mp hz).trans hra)
  have herror := (crosscap_pivot_difference (fderiv ℝ g z) (fderiv ℝ crosscap z)).trans_lt
    ((hgc z).2.trans_le (min_le_right _ _))
  have hpositive : 0 < (fderiv ℝ g z 1).1 :=
    by linarith [(abs_lt.mp herror).1]
  exact minors_ne_zero (hginj z) hpositive.ne' hzero
