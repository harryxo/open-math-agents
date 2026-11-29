import OMAStatements.S_arxiv_2604_00376
import Mathlib

namespace OMA.P_arxiv_2604_00376

open Set
open OMA.S_arxiv_2604_00376

private theorem eq_endpoints_of_deriv_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) : f b = f a := by
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab hcont hderiv
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hab.ne'))

private theorem flux_at_outer_radius {flux : ℝ → ℝ} {radius : ℝ} (hradius : 1 < radius)
    (hcont : ContinuousOn flux (Icc 0 radius)) (horigin : flux 0 = 0)
    (hinside : ∀ r ∈ Ioo 0 1, HasDerivAt flux (-(r ^ 2)) r)
    (houtside : ∀ r ∈ Ioo 1 radius, HasDerivAt flux 0 r) : flux radius = -1 / 3 := by
  have hcore : ContinuousOn flux (Icc 0 1) :=
    hcont.mono (fun _ hr => ⟨hr.1, hr.2.trans hradius.le⟩)
  have hcubic (r : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (r ^ 2) r := by
    simpa using (hasDerivAt_pow 3 r).div_const (3 : ℝ)
  have hcorrected : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => flux t + t ^ 3 / 3) 0 r := by
    intro r hr
    simpa only [neg_add_cancel] using (hinside r hr).fun_add (hcubic r)
  have hcoreBalance := eq_endpoints_of_deriv_zero zero_lt_one
    (hcore.add ((continuous_id.pow 3).div_const 3).continuousOn) hcorrected
  have hinterface : flux 1 = -1 / 3 := by
    norm_num [horigin] at hcoreBalance
    linarith
  have hexterior : ContinuousOn flux (Icc 1 radius) :=
    hcont.mono (fun _ hr => ⟨zero_le_one.trans hr.1, hr.2⟩)
  exact (eq_endpoints_of_deriv_zero hradius hexterior houtside).trans hinterface

private theorem no_radial_solution {a radius : ℝ} (ha : a < 1 / 3) (hradius : 1 < radius) :
    ¬ ∃ profile, IsRadialSolution a radius profile := by
  rintro ⟨profile, flux, _, hcont, horigin, _, hinside, houtside, _, hboundary⟩
  have hradiusPos : 0 < radius := zero_lt_one.trans hradius
  rw [flux_at_outer_radius hradius hcont horigin hinside houtside, abs_div,
    abs_of_pos (pow_pos hradiusPos 2), show |(-1 / 3 : ℝ)| = 1 / 3 by norm_num] at hboundary
  have hcross := (div_eq_div_iff (pow_ne_zero 2 hradiusPos.ne')
    (pow_ne_zero 10 hradiusPos.ne')).mp hboundary
  have hscaled : radius ^ 8 = 3 * a := by
    have hfactor : radius ^ 10 = radius ^ 8 * radius ^ 2 := by ring
    rw [hfactor] at hcross
    have hcancel : (radius ^ 8 / 3) * radius ^ 2 = a * radius ^ 2 := by
      calc
        (radius ^ 8 / 3) * radius ^ 2 = (1 / 3 : ℝ) * (radius ^ 8 * radius ^ 2) := by ring
        _ = a * radius ^ 2 := hcross
    have hquot := mul_right_cancel₀ (pow_ne_zero 2 hradiusPos.ne') hcancel
    linarith
  have hlarge : 1 < radius ^ 8 := one_lt_pow₀ hradius (by decide)
  linarith

end OMA.P_arxiv_2604_00376

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00376.main := by
  intro a _ ha
  constructor
  · rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
    calc
      4 * Real.pi * a < 4 * Real.pi * (1 / 3) := mul_lt_mul_of_pos_left ha (by positivity)
      _ = Real.pi * 4 / 3 := by ring
  · intro radius hradius
    exact OMA.P_arxiv_2604_00376.no_radial_solution ha hradius
