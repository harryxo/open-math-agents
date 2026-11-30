import OMAStatements.S_mo_265669
import Mathlib

namespace OMA.P_mo_265669


open MeasureTheory Complex ComplexConjugate

lemma int_mul (F : ℝ → ℂ) (hF : Integrable F) (t : ℝ) :
    Integrable (fun x : ℝ => cexp (t * x * I) * F x) := by
  refine hF.mono ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hF.1
  · filter_upwards with x
    have : ‖cexp (t * x * I)‖ = 1 := by
      rw [show (t : ℂ) * x * I = ((t * x : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, this, one_mul]

lemma charFun_wd (u : ℝ → ℝ) (hu : Integrable u) (t : ℝ) :
    charFun (volume.withDensity fun x => ENNReal.ofReal (u x)) t =
      ∫ x : ℝ, ((Real.toNNReal (u x) : ℝ) : ℂ) * cexp (t * x * I) := by
  rw [charFun_apply_real]
  have hm : AEMeasurable (fun x => Real.toNNReal (u x)) volume :=
    hu.aemeasurable.real_toNNReal
  have := integral_withDensity_eq_integral_smul₀ hm (fun x : ℝ => cexp (t * x * I))
  simp only [ENNReal.ofReal] at *
  rw [this]
  congr 1

lemma real_case (u : ℝ → ℝ) (hu : Integrable u)
    (h0 : ∀ t : ℝ, ∫ x : ℝ, cexp (t * x * I) * (u x : ℂ) = 0) : u =ᵐ[volume] 0 := by
  have hn : Integrable (fun x => -u x) := hu.neg
  have : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (u x)) :=
    isFiniteMeasure_withDensity_ofReal hu.2
  have : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (-u x)) :=
    isFiniteMeasure_withDensity_ofReal hn.2
  have heq : (volume.withDensity fun x => ENNReal.ofReal (u x)) =
      volume.withDensity fun x => ENNReal.ofReal (-u x) := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_wd u hu t, charFun_wd (fun x => -u x) hn t]
    have i1 : Integrable (fun x : ℝ => ((Real.toNNReal (u x) : ℝ) : ℂ) * cexp (t * x * I)) :=
      (int_mul _ hu.real_toNNReal.ofReal t).congr (by filter_upwards with x; exact mul_comm _ _)
    have i2 : Integrable (fun x : ℝ => ((Real.toNNReal (-u x) : ℝ) : ℂ) * cexp (t * x * I)) :=
      (int_mul _ hn.real_toNNReal.ofReal t).congr (by filter_upwards with x; exact mul_comm _ _)
    rw [← sub_eq_zero, ← integral_sub i1 i2]
    rw [← h0 t]
    apply integral_congr_ae
    filter_upwards with x
    have : ((Real.toNNReal (u x) : ℝ) : ℂ) - ((Real.toNNReal (-u x) : ℝ) : ℂ) = (u x : ℂ) := by
      rw [← Complex.ofReal_sub]
      congr 1
      rcases le_total 0 (u x) with h | h
      · simp [Real.toNNReal_of_nonneg h, Real.toNNReal_of_nonpos (by linarith : -u x ≤ 0)]
      · simp [Real.toNNReal_of_nonpos h, Real.toNNReal_of_nonneg (by linarith : 0 ≤ -u x)]
    rw [← sub_mul, this, mul_comm]
  have hfin : ∫⁻ x, ENNReal.ofReal (u x) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hu.2.ne (lintegral_mono fun x => ?_)
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  rw [withDensity_eq_iff hu.aemeasurable.ennreal_ofReal hn.aemeasurable.ennreal_ofReal
    hfin] at heq
  filter_upwards [heq] with x hx
  simp only [Pi.zero_apply]
  rcases lt_trichotomy (u x) 0 with h | h | h
  · have : ENNReal.ofReal (u x) = 0 := ENNReal.ofReal_of_nonpos h.le
    rw [this, eq_comm, ENNReal.ofReal_eq_zero] at hx
    linarith
  · exact h
  · have : ENNReal.ofReal (-u x) = 0 := ENNReal.ofReal_of_nonpos (by linarith)
    rw [this, ENNReal.ofReal_eq_zero] at hx
    linarith

lemma key (F : ℝ → ℂ) (t : ℝ) : OMA.S_mo_265669.transform F (-t) = ∫ x : ℝ, cexp (t * x * I) * F x := by
  unfold OMA.S_mo_265669.transform
  congr 1
  funext x
  congr 2
  push_cast
  ring

end OMA.P_mo_265669

open MeasureTheory Complex ComplexConjugate OMA.P_mo_265669

theorem OMA.solution : type_of% @OMA.S_mo_265669.main := by
  intro f g hf hg ht
  have hh : Integrable (fun x => f x - g x) := hf.sub hg
  have H : ∀ t : ℝ, ∫ x : ℝ, cexp (t * x * I) * (f x - g x) = 0 := by
    intro t
    simp_rw [mul_sub]
    rw [integral_sub (int_mul f hf t) (int_mul g hg t), ← key, ← key, ht, sub_self]
  have hc : Integrable (fun x => conj (f x - g x)) := hh.mono (Complex.continuous_conj.comp_aestronglyMeasurable hh.1)
    (by filter_upwards with x; first | exact (Complex.norm_conj _).le | (rw [← map_sub]; exact (Complex.norm_conj _).le))
  have Hc : ∀ t : ℝ, ∫ x : ℝ, cexp (t * x * I) * conj (f x - g x) = 0 := by
    intro t
    have h1 := H (-t)
    calc ∫ x : ℝ, cexp (t * x * I) * conj (f x - g x)
        = ∫ x : ℝ, conj (cexp (((-t : ℝ) : ℂ) * x * I) * (f x - g x)) := by
          apply integral_congr_ae
          filter_upwards with x
          rw [map_mul, ← Complex.exp_conj]
          congr 2
          simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
      _ = conj (∫ x : ℝ, cexp (((-t : ℝ) : ℂ) * x * I) * (f x - g x)) := integral_conj
      _ = 0 := by rw [h1, map_zero]
  have hre : (fun x => (f x - g x).re) =ᵐ[volume] 0 := by
    refine real_case _ hh.re fun t => ?_
    have e : ∀ x : ℝ, cexp (t * x * I) * (((f x - g x).re : ℝ) : ℂ) =
        (cexp (t * x * I) * (f x - g x) + cexp (t * x * I) * conj (f x - g x)) / 2 := by
      intro x
      rw [Complex.re_eq_add_conj]
      ring
    simp_rw [e]
    rw [integral_div, integral_add (int_mul _ hh t) (int_mul _ hc t), H, Hc]
    simp
  have him : (fun x => (f x - g x).im) =ᵐ[volume] 0 := by
    refine real_case _ hh.im fun t => ?_
    have e : ∀ x : ℝ, cexp (t * x * I) * (((f x - g x).im : ℝ) : ℂ) =
        (cexp (t * x * I) * (f x - g x) - cexp (t * x * I) * conj (f x - g x)) / (2 * I) := by
      intro x
      rw [Complex.im_eq_sub_conj]
      ring
    simp_rw [e]
    rw [integral_div, integral_sub (int_mul _ hh t) (int_mul _ hc t), H, Hc]
    simp
  filter_upwards [hre, him] with x h1 h2
  simp only [Pi.zero_apply] at h1 h2
  have : f x - g x = 0 := Complex.ext (by simpa using h1) (by simpa using h2)
  exact sub_eq_zero.mp this

