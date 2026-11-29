import OMAStatements.S_mo_155841
import Mathlib

open scoped Topology

namespace OMA.P_mo_155841

open OMA.S_mo_155841

private theorem analyticAt_gamma_of_re_pos {a : ℂ} (ha : 0 < a.re) :
    AnalyticAt ℂ Complex.Gamma a := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hnear : ∀ᶠ z : ℂ in 𝓝 a, 0 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ha
  filter_upwards [hnear] with z hz
  apply Complex.differentiableAt_Gamma
  intro m hm
  have hre := congrArg Complex.re hm
  simp at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem gamma_phase (p : ℕ) (hp : Nat.Prime p) :
    ∃ k : ℕ, (Real.pi : ℂ) * (Complex.Gamma (p : ℂ) + 1) / (p : ℂ) =
      (k : ℂ) * (Real.pi : ℂ) := by
  have hfac : ((Nat.factorial (p - 1) : ℕ) : ZMod p) = -1 :=
    (Nat.prime_iff_fac_equiv_neg_one hp.ne_one).mp hp
  have hdvd : p ∣ (p - 1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hfac, neg_add_cancel]
  obtain ⟨k, hk⟩ := hdvd
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨k, ?_⟩
  have hp₁ : ((p - 1 : ℕ) : ℂ) + 1 = (p : ℂ) := by
    exact_mod_cast Nat.sub_add_cancel hp.one_lt.le
  rw [← hp₁, Complex.Gamma_nat_eq_factorial, hp₁, ← Nat.cast_one (R := ℂ),
    ← Nat.cast_add, hk, Nat.cast_mul]
  field_simp

-- A local analytic factor after dividing by the linear term has the derivative as its value.
private theorem factor_at_root {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hzero : f a = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = deriv f a ∧
      ∀ᶠ z in 𝓝 a, f z = (z - a) * g z := by
  have hone : (↑(1 : ℕ) : ℕ∞) ≤ analyticOrderAt f a :=
    Order.one_le_iff_ne_zero.mpr (hf.analyticOrderAt_ne_zero.mpr hzero)
  obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt hf (n := 1)).mp hone
  have heq : f =ᶠ[𝓝 a] fun z ↦ (z - a) * g z := by
    change ∀ᶠ z in 𝓝 a, f z = (z - a) * g z
    simpa only [pow_one, smul_eq_mul] using hfg
  have hlin : HasDerivAt (fun z : ℂ ↦ z - a) 1 a :=
    (hasDerivAt_id a).sub_const a
  have hprod := (hlin.mul hg.differentiableAt.hasDerivAt).congr_of_eventuallyEq heq
  have hder : deriv f a = g a := by simpa using hprod.deriv
  exact ⟨g, hg, hder.symm, heq⟩

private theorem deriv_im_eq_zero {f : ℂ → ℂ} {g : ℝ → ℝ} {a : ℝ}
    (hf : DifferentiableAt ℂ f (a : ℂ)) (hg : DifferentiableAt ℝ g a)
    (heq : (fun x : ℝ ↦ f x) = fun x : ℝ ↦ (g x : ℂ)) :
    (deriv f (a : ℂ)).im = 0 := by
  have h : deriv f (a : ℂ) = (↑(deriv g a : ℝ) : ℂ) := by
    rw [← hf.hasDerivAt.comp_ofReal.deriv, heq, hg.hasDerivAt.ofReal_comp.deriv]
  rw [h, Complex.ofReal_im]

theorem order_at_prime (p : ℕ) (hp : Nat.Prime p) : analyticOrderAt P (p : ℂ) = 2 := by
  let a : ℂ := p
  let f : ℂ → ℂ := fun z ↦ Complex.sin ((Real.pi : ℂ) * z)
  let g : ℂ → ℂ := fun z ↦ Complex.sin ((Real.pi : ℂ) * (Complex.Gamma z + 1) / z)
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hGamma : AnalyticAt ℂ Complex.Gamma a :=
    analyticAt_gamma_of_re_pos (by simpa [a] using hpR)
  have hf : AnalyticAt ℂ f a := by unfold f; fun_prop
  have hg : AnalyticAt ℂ g a := by unfold g; fun_prop
  have hf₀ : f a = 0 := by simpa [f, a, mul_comm] using Complex.sin_nat_mul_pi p
  have hg₀ : g a = 0 := by
    obtain ⟨k, hk⟩ := gamma_phase p hp
    simpa [g, a, hk] using Complex.sin_nat_mul_pi k
  obtain ⟨F, hF, hFder, hfF⟩ := factor_at_root hf hf₀
  obtain ⟨G, hG, hGder, hgG⟩ := factor_at_root hg hg₀
  have hFval : F a = ((Real.cos (Real.pi * p) * Real.pi : ℝ) : ℂ) := by
    rw [hFder]
    have hd := (Complex.hasDerivAt_sin ((Real.pi : ℂ) * a)).comp a
      ((hasDerivAt_id a).const_mul (Real.pi : ℂ))
    simpa only [f, a, Function.comp_def, id_eq, mul_one, Complex.ofReal_mul,
      Complex.ofReal_cos, Complex.ofReal_natCast] using hd.deriv
  have hFreal : (F a).im = 0 := by simp only [hFval, Complex.ofReal_im]
  have hFne : (F a).re ≠ 0 := by
    rw [hFval, Complex.ofReal_re, mul_comm Real.pi, Real.cos_nat_mul_pi]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) Real.pi_ne_zero
  have hGreal : (G a).im = 0 := by
    rw [hGder]
    let gr : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * (Real.Gamma x + 1) / x)
    have hgrGamma : DifferentiableAt ℝ Real.Gamma (p : ℝ) :=
      Real.differentiableAt_Gamma fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpRne : (p : ℝ) ≠ 0 := hpR.ne'
    have hgr : DifferentiableAt ℝ gr (p : ℝ) := by unfold gr; fun_prop
    change (deriv g (((p : ℝ)) : ℂ)).im = 0
    apply deriv_im_eq_zero (g := gr) (by simpa [a] using hg.differentiableAt) hgr
    funext x
    simp [g, gr, Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_add, Complex.Gamma_ofReal]
  have hP : AnalyticAt ℂ P a := by
    change AnalyticAt ℂ (fun z ↦ f z ^ 2 + g z ^ 2) a
    fun_prop
  apply (hP.analyticOrderAt_eq_natCast (n := 2)).mpr
  refine ⟨fun z ↦ F z ^ 2 + G z ^ 2, by fun_prop, ?_, ?_⟩
  · intro h
    have hre := congrArg Complex.re h
    simp only [pow_two, Complex.add_re, Complex.mul_re, hFreal, hGreal,
      mul_zero, sub_zero, Complex.zero_re] at hre
    have hpos := mul_self_pos.mpr hFne
    nlinarith [sq_nonneg (G a).re]
  · filter_upwards [hfF, hgG] with z hzF hzG
    change f z ^ 2 + g z ^ 2 = (z - a) ^ 2 * (F z ^ 2 + G z ^ 2)
    rw [hzF, hzG]
    ring

end OMA.P_mo_155841

theorem OMA.solution : type_of% @OMA.S_mo_155841.main := by
  exact OMA.P_mo_155841.order_at_prime
