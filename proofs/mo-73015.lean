import OMAStatements.S_mo_73015
import Mathlib

namespace OMA.P_mo_73015

open Set MeasureTheory OMA.S_mo_73015

private theorem pointwise_remainder {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) {m x M : ℝ}
    (hM : ∀ t ∈ uIcc m x, |iteratedDeriv 3 g t| ≤ M) :
    |g x - quadraticTaylor g m x| ≤ M / 6 * |x - m| ^ 3 := by
  by_cases hx : m = x
  · subst x
    simp [quadraticTaylor]
  have hg₃ : ContDiff ℝ 3 g := hg.of_le le_top
  obtain ⟨t, ht, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hx hg₃.contDiffOn
  have hderiv (k : ℕ) :
      iteratedDerivWithin k g (uIcc m x) m = iteratedDeriv k g m :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      (hg.of_le le_top).contDiffAt left_mem_uIcc
  have hTaylor : taylorWithinEval g 2 (uIcc m x) m x = quadraticTaylor g m x := by
    rw [taylorWithinEval_succ g 1, taylorWithinEval_succ g 0, taylor_within_zero_eval,
      hderiv, hderiv]
    norm_num [quadraticTaylor, iteratedDeriv_one, smul_eq_mul, Nat.factorial]
    ring
  rw [hTaylor] at hrem
  norm_num [Nat.factorial] at hrem
  rw [hrem, abs_div, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  calc
    _ ≤ M * |x - m| ^ 3 / 6 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hM t (Ioo_subset_Icc_self ht)) (by positivity))
        (by norm_num)
    _ = _ := by ring

end OMA.P_mo_73015

open MeasureTheory OMA.S_mo_73015 OMA.P_mo_73015

theorem OMA.solution : type_of% @OMA.S_mo_73015.main := by
  intro Ω _ μ _ X hX g hg M hM
  let m := ∫ ω, X ω ∂μ
  change |(∫ ω, g (X ω) ∂μ) - (∫ ω, quadraticTaylor g m (X ω) ∂μ)| ≤
    M / 6 * ∫ ω, |X ω - m| ^ 3 ∂μ
  have hc : MemLp (fun ω => X ω - m) 3 μ := hX.sub (memLp_const m)
  have hc₁ := hc.integrable (by norm_num)
  have hc₂ : MemLp (fun ω => X ω - m) 2 μ := hc.mono_exponent (by norm_num)
  have hTaylor : Integrable (fun ω => quadraticTaylor g m (X ω)) μ :=
    ((integrable_const (g m)).fun_add (hc₁.const_mul (deriv g m))).fun_add
      (hc₂.integrable_sq.const_mul (iteratedDeriv 2 g m / 2))
  have hc₃ : Integrable (fun ω => |X ω - m| ^ 3) μ := by
    simpa only [Real.norm_eq_abs] using hc.integrable_norm_pow (p := 3) (by decide)
  have hbound := hc₃.const_mul (M / 6)
  have hpoint :
      ∀ᵐ ω ∂μ, |g (X ω) - quadraticTaylor g m (X ω)| ≤ M / 6 * |X ω - m| ^ 3 := by
    filter_upwards [hM] with ω hω using pointwise_remainder hg hω
  have hmeas := hg.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hrem : Integrable (fun ω => g (X ω) - quadraticTaylor g m (X ω)) μ :=
    hbound.mono' (hmeas.sub hTaylor.aestronglyMeasurable) (by
      simpa only [Real.norm_eq_abs] using hpoint)
  have hcomp : Integrable (fun ω => g (X ω)) μ := by
    simpa only [sub_add_cancel] using hrem.fun_add hTaylor
  rw [← integral_sub hcomp hTaylor, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hrem.abs hbound hpoint)
