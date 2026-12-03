import OMAStatements.S_mo_331531
import Mathlib

open Filter Topology

namespace OMA.P_mo_331531

open OMA.S_mo_331531

private theorem inverseSolvesHeun :
    SolvesHeunNearZero 2 4 1 3 1 2 (fun z : ℂ => z⁻¹) := by
  refine ⟨by norm_num, by norm_num, by norm_num, 1, by norm_num, ?_⟩
  intro z _ hz hz₁ hz₂
  have hsecond : HasDerivAt (fun w : ℂ => -(w ^ 2)⁻¹) (2 / z ^ 3) z := by
    have h := (hasDerivAt_zpow (-2) z (Or.inl hz)).neg
    change HasDerivAt (fun w : ℂ => -(w ^ (-2 : ℤ)))
      (-(((-2 : ℤ) : ℂ) * z ^ ((-2 : ℤ) - 1))) z at h
    simpa [show (-2 : ℤ) - 1 = -3 by decide, zpow_neg, div_eq_mul_inv] using h
  refine ⟨(hasDerivAt_inv hz).differentiableAt, ?_, ?_⟩
  · simpa only [deriv_inv'] using hsecond.differentiableAt
  · rw [deriv_inv', hsecond.deriv]
    norm_num
    field_simp [hz, sub_ne_zero.mpr hz₁, sub_ne_zero.mpr hz₂] <;> ring

end OMA.P_mo_331531

open OMA.P_mo_331531

theorem OMA.solution : type_of% @OMA.S_mo_331531.main := by
  constructor
  · intro _ _ _ _ _ _ y _ hy hy₀
    have hc : ContinuousAt (fun z => (y z).re) 0 :=
      Complex.continuous_re.continuousAt.comp hy.continuousAt
    obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
    refine ⟨r, hr, fun z hz => ?_⟩
    have hdist := h (show dist z 0 < r by simpa only [dist_zero_right] using hz)
    rw [show (y 0).re = 1 by simp [hy₀], Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  · refine ⟨2, 4, 1, 3, 1, fun z => z⁻¹, inverseSolvesHeun, ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := ({0} : Set ℂ)ᶜ)]
        with z hz
      exact (mul_inv_cancel₀ (by simpa using hz)).symm
    · intro r hr
      have hhalf : 0 < r / 2 := by linarith
      have hsmall : r / 2 < r := by linarith
      have hnorm : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hhalf]
      have hinv : 0 < (((r / 2 : ℝ) : ℂ)⁻¹).re := by
        rw [← Complex.ofReal_inv, Complex.ofReal_re]
        exact inv_pos.mpr hhalf
      refine ⟨⟨(r / 2 : ℝ), hnorm.symm ▸ hhalf, hnorm.symm ▸ hsmall, hinv⟩, ?_⟩
      refine ⟨-((r / 2 : ℝ) : ℂ), ?_, ?_, ?_⟩
      · rwa [norm_neg, hnorm]
      · rwa [norm_neg, hnorm]
      · simpa only [inv_neg, Complex.neg_re] using neg_lt_zero.mpr hinv
