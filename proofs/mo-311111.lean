import OMAStatements.S_mo_311111
import Mathlib

namespace OMA.P_mo_311111

open OMA.S_mo_311111 Complex Set Metric
open scoped Real

/-- A nonvanishing map of a disk cannot stay within one radius of the identity
on a concentric circle. A logarithm on the disk would give a periodic argument
on the circle, whereas the ratio to the identity has a principal argument. -/
private theorem zero_of_circle {F : ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hc : Continuous F)
    (hclose : ∀ z : ℂ, ‖z‖ = r → ‖F z - z‖ < r) :
    ∃ z ∈ ball (0 : ℂ) R, F z = 0 := by
  by_contra! hn
  have hR : 0 < R := hr.trans hrR
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
    letI := (convex_ball (0 : ℂ) R).contractibleSpace ⟨0, mem_ball_self hR⟩
    change SimplyConnectedSpace (ball (0 : ℂ) R)
    infer_instance
  obtain ⟨L, hLc, hL⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball
    hc.continuousOn (by rintro ⟨z, hz, hF⟩; exact hn z hz hF)
  let c : ℝ → ℂ := fun t => (r : ℂ) * exp ((t : ℂ) * I)
  have hcc : Continuous c := by unfold c; fun_prop
  have hnorm (t : ℝ) : ‖c t‖ = r := by
    simp [c, norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
  have hmem (t : ℝ) : c t ∈ ball (0 : ℂ) R := by
    simpa [mem_ball, dist_zero_right, hnorm] using hrR
  have hne (t : ℝ) : c t ≠ 0 := by
    intro he
    exact hr.ne' (by simpa [he] using (hnorm t).symm)
  let q : ℝ → ℂ := fun t => F (c t) / c t
  have hq (t : ℝ) : q t ≠ 0 := div_ne_zero (hn _ (hmem t)) (hne t)
  have hqc : Continuous q := (hc.comp hcc).div hcc hne
  have hslit (t : ℝ) : q t ∈ slitPlane := by
    have hb : ‖q t - 1‖ < 1 := by
      dsimp [q]
      rw [← div_self (hne t), ← sub_div, norm_div, hnorm]
      exact (div_lt_iff₀ hr).2 (by simpa using hclose (c t) (hnorm t))
    have ha := (abs_re_le_norm (q t - 1)).trans_lt hb
    have hp : 0 < (q t).re := by
      simp only [sub_re, one_re] at ha
      linarith [(abs_lt.mp ha).1]
    exact Or.inl hp
  let D : ℝ → ℂ := fun t => L (c t) - log (q t) -
    ((Real.log r : ℂ) + (t : ℂ) * I)
  have hDc : Continuous D := by
    have hcomp : Continuous (L ∘ c) := hLc.comp_continuous hcc hmem
    have hlog : Continuous (log ∘ q) :=
      continuous_iff_continuousAt.mpr fun t =>
        (continuousAt_clog (hslit t)).comp hqc.continuousAt
    have hlinear : Continuous (fun t : ℝ => (Real.log r : ℂ) + (t : ℂ) * I) := by
      fun_prop
    exact (hcomp.sub hlog).sub hlinear
  have hDexp (t : ℝ) : exp (D t) = 1 := by
    have he : exp ((Real.log r : ℂ) + (t : ℂ) * I) = c t := by
      simp only [c, exp_add, ← ofReal_exp, Real.exp_log hr]
    have hL' : exp (L (c t)) = F (c t) := hL (hmem t)
    dsimp only [D]
    rw [exp_sub, exp_sub, hL', exp_log (hq t), he]
    dsimp [q]
    field_simp [hne t, hn _ (hmem t)]
  have hinteger (t : ℝ) : ∃ n : ℤ, (D t).im = 2 * π * n := by
    obtain ⟨n, h⟩ := exp_eq_one_iff.mp (hDexp t)
    refine ⟨n, ?_⟩
    rw [h]
    simp [mul_im] <;> ring
  have hperiod : c (2 * π) = c 0 := by
    simp [c, Complex.exp_two_pi_mul_I]
  have hDp : (D (2 * π)).im = (D 0).im - 2 * π := by
    simp [D, q, hperiod, sub_im, add_im, mul_im] <;> ring
  obtain ⟨n, hn0⟩ := hinteger 0
  have hp := Real.pi_pos
  have hI : (D 0).im - π ∈ Icc ((D (2 * π)).im) ((D 0).im) := by
    rw [hDp]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ (2 * π) 0
    (continuous_im.comp hDc) hI
  obtain ⟨m, hm⟩ := hinteger t
  change (D t).im = (D 0).im - π at ht
  rw [hm, hn0] at ht
  have hCast : ((2 * m : ℤ) : ℝ) = ((2 * n - 1 : ℤ) : ℝ) := by
    push_cast
    apply mul_right_cancel₀ hp.ne'
    linarith only [ht]
  have hInt : 2 * m = 2 * n - 1 := by exact_mod_cast hCast
  omega

private noncomputable def witness (z : ℂ) : ℝ × ℂ :=
  (Real.sin z.re, ((Real.sin z.re * Real.sin z.im : ℝ) : ℂ) +
    (1 - Real.cos z.im) • I)

private theorem periodic_witness : TorusPeriodic witness := by
  constructor <;> intro z
  · simp [witness, add_re, add_im, Real.sin_add_two_pi]
  · simp [witness, add_re, add_im, smul_re, smul_im, Real.sin_add_two_pi, Real.cos_add_two_pi]

private theorem smooth_witness : ContDiff ℝ 1 witness := by
  change ContDiff ℝ 1 (fun z : ℂ => (Real.sin (reCLM z),
    ofRealCLM (Real.sin (reCLM z) * Real.sin (imCLM z)) +
      (1 - Real.cos (imCLM z)) • I))
  fun_prop

private abbrev Derivative := ℂ →L[ℝ] ℝ × ℂ

private noncomputable def minor (D : Derivative) : ℂ :=
  (D 1).1 • (D I).2 - (D I).1 • (D 1).2

private noncomputable def data (D : Derivative) : ℝ × ℂ := ((D 1).1, minor D)

private theorem continuous_data : Continuous data := by
  unfold data minor
  fun_prop

private theorem minor_ne_zero {D : Derivative} (hD : Function.Injective D)
    (hD1 : (D 1).1 ≠ 0) : minor D ≠ 0 := by
  intro hm
  let v : ℂ := (D 1).1 • I - (D I).1 • 1
  have hv : D v = D 0 := by
    change D ((D 1).1 • I - (D I).1 • 1) = D 0
    rw [map_sub, D.map_smul, D.map_smul, map_zero]
    apply Prod.ext
    · change (D 1).1 * (D I).1 - (D I).1 * (D 1).1 = 0
      ring
    · exact hm
  apply hD1
  have he := congrArg Complex.im (hD hv)
  simpa [v, sub_im, smul_im] using he

private theorem derivatives (z : ℂ) :
    (fderiv ℝ witness z 1).1 = Real.cos z.re ∧
    (fderiv ℝ witness z I).1 = 0 ∧
    (fderiv ℝ witness z I).2 =
      ((Real.sin z.re * Real.cos z.im : ℝ) : ℂ) + Real.sin z.im • I := by
  have hx := (Real.hasDerivAt_sin z.re).comp_hasFDerivAt z reCLM.hasFDerivAt
  have hy := (Real.hasDerivAt_sin z.im).comp_hasFDerivAt z imCLM.hasFDerivAt
  have hcos := (Real.hasDerivAt_cos z.im).comp_hasFDerivAt z imCLM.hasFDerivAt
  have hxy := ofRealCLM.hasFDerivAt.comp z (hx.mul hy)
  have hterm := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) z).sub hcos).smul_const I
  have h := hx.prodMk (hxy.add hterm)
  change HasFDerivAt witness _ z at h
  rw [h.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, mul_comm]

private theorem minor_witness (z : ℂ) :
    minor (fderiv ℝ witness z) = Real.cos z.re •
      (((Real.sin z.re * Real.cos z.im : ℝ) : ℂ) + Real.sin z.im • I) := by
  obtain ⟨h1, h2, h3⟩ := derivatives z
  simp [minor, h1, h2, h3]

private theorem minor_origin :
    HasFDerivAt (fun z => minor (fderiv ℝ witness z)) (.id ℝ ℂ) 0 := by
  simp only [minor_witness]
  have hsinx := (Real.hasDerivAt_sin (0 : ℂ).re).comp_hasFDerivAt (0 : ℂ) reCLM.hasFDerivAt
  have hcosx := (Real.hasDerivAt_cos (0 : ℂ).re).comp_hasFDerivAt (0 : ℂ) reCLM.hasFDerivAt
  have hsiny := (Real.hasDerivAt_sin (0 : ℂ).im).comp_hasFDerivAt (0 : ℂ) imCLM.hasFDerivAt
  have hcosy := (Real.hasDerivAt_cos (0 : ℂ).im).comp_hasFDerivAt (0 : ℂ) imCLM.hasFDerivAt
  have h := hcosx.smul ((ofRealCLM.hasFDerivAt.comp (0 : ℂ) (hsinx.mul hcosy)).add
    (hsiny.smul_const I))
  change HasFDerivAt (fun z : ℂ => Real.cos z.re •
    (((Real.sin z.re * Real.cos z.im : ℝ) : ℂ) + Real.sin z.im • I)) _ 0 at h
  refine h.congr_fderiv ?_
  ext z <;> simp [Function.comp_apply, ContinuousLinearMap.smulRight_apply, smul_re, smul_im]

private theorem obstruction : ∃ ε > (0 : ℝ), ∀ g : ℂ → ℝ × ℂ,
    ContDiff ℝ 1 g → CloseInC1 ε witness g →
      ∃ z, ¬ Function.Injective (fderiv ℝ g z) := by
  let D := fderiv ℝ witness
  have hD : Continuous D := smooth_witness.continuous_fderiv (by decide)
  have hD0 : (D 0 1).1 = 1 := by simpa [D] using (derivatives 0).1
  have hdata : Continuous (data ∘ D) := continuous_data.comp hD
  have hA : Continuous (fun z => (D z 1).1) := by
    have h := continuous_fst.comp hdata
    exact h
  have hAnear : ∀ᶠ z in nhds (0 : ℂ), |(D z 1).1 - 1| < 1 / 4 := by
    have hn := (Metric.continuousAt_iff.mp (hA.continuousAt (x := 0))) (1 / 4) (by norm_num)
    obtain ⟨δ, hδ, hδ'⟩ := hn
    filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with z hz
    simpa [Real.dist_eq, hD0] using hδ' hz
  have hDnear : ∀ᶠ z in nhds (0 : ℂ), ‖D z - D 0‖ < 1 := by
    have he : ∀ᶠ z in nhds (0 : ℂ), D z ∈ ball (D 0) 1 :=
      hD.continuousAt.preimage_mem_nhds (ball_mem_nhds (D 0) zero_lt_one)
    simpa only [mem_ball, dist_eq_norm] using he
  have hsmall : ∀ᶠ z in nhds (0 : ℂ), ‖minor (D z) - z‖ ≤ 1 / 4 * ‖z‖ := by
    have hm0 : minor (D 0) = 0 := by simp [D, minor_witness]
    simpa [D, hm0, minor_witness] using minor_origin.isLittleO.def (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hAnear.and (hDnear.and hsmall))
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith
  have hcompact : IsCompact (closedBall (D 0) 2) := isCompact_closedBall _ _
  have hunif := hcompact.uniformContinuousOn_of_continuous continuous_data.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hunif
    (min (1 / 4) (r / 4)) (lt_min (by norm_num) (by positivity))
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro g hg hclose
  let G := fderiv ℝ g
  have hG : Continuous G := hg.continuous_fderiv (by decide)
  have hcomp (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
      dist (data (G z)) (data (D z)) < min (1 / 4) (r / 4) := by
    have hg' : dist (G z) (D z) < min δ 1 := by
      simpa [G, D, dist_eq_norm] using (hclose z).2
    have hd' : dist (D z) (D 0) < 1 := by
      simpa [dist_eq_norm] using (hball z hz).2.1
    have hgball : G z ∈ closedBall (D 0) 2 := mem_closedBall.mpr <| by
      linarith [dist_triangle (G z) (D z) (D 0), hg'.trans_le (min_le_right _ _)]
    exact hδ' (G z) hgball (D z) (mem_closedBall.mpr (by linarith))
      (hg'.trans_le (min_le_left _ _))
  have hF := continuous_snd.comp (continuous_data.comp hG)
  have hbound (z : ℂ) (hz : ‖z‖ = r) : ‖minor (G z) - z‖ < r := by
    have hz' : z ∈ ball (0 : ℂ) R := by simpa [mem_ball, dist_zero_right, hz] using hrR
    have hdist : ‖minor (G z) - minor (D z)‖ < r / 4 := by
      have he := (hcomp z hz').trans_le (min_le_right _ _)
      rw [Prod.dist_eq, max_lt_iff] at he
      simpa [data, dist_eq_norm] using he.2
    have htri : ‖minor (G z) - z‖ ≤
        ‖minor (G z) - minor (D z)‖ + ‖minor (D z) - z‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (minor (G z) - minor (D z)) (minor (D z) - z)
    linarith [(hball z hz').2.2, hz]
  obtain ⟨z, hz, hz0⟩ := zero_of_circle hr hrR hF hbound
  refine ⟨z, fun hi => ?_⟩
  have hd := (hcomp z hz).trans_le (min_le_left _ _)
  have hp : |(G z 1).1 - (D z 1).1| < 1 / 4 := by
    rw [Prod.dist_eq, max_lt_iff] at hd
    simpa [data, Real.dist_eq] using hd.1
  have hpos : 0 < (G z 1).1 := by linarith [(abs_lt.mp hp).1, (abs_lt.mp (hball z hz).1).1]
  exact minor_ne_zero hi hpos.ne' hz0

theorem result : ¬ ∀ f : ℂ → ℝ × ℂ, TorusPeriodic f → ContDiff ℝ 1 f →
    ∀ ε > (0 : ℝ), ∃ g : ℂ → ℝ × ℂ, TorusPeriodic g ∧ ContDiff ℝ 1 g ∧
      (∀ z, Function.Injective (fderiv ℝ g z)) ∧ CloseInC1 ε f g := by
  intro h
  obtain ⟨ε, hε, he⟩ := obstruction
  obtain ⟨g, _, hCg, hg, hc⟩ := h witness periodic_witness smooth_witness ε hε
  obtain ⟨z, hz⟩ := he g hCg hc
  exact hz (hg z)

end OMA.P_mo_311111

theorem OMA.solution : type_of% @OMA.S_mo_311111.main := by
  exact OMA.P_mo_311111.result
