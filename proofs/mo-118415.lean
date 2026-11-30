import OMAStatements.S_mo_118415
import Mathlib

namespace OMA.P_mo_118415

open MeasureTheory
open scoped ENNReal

theorem pointwise {d n : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ≥0∞)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    OMA.S_mo_118415.residual x s ≤
      r ^ 2 + (edist x 0) ^ 2 *
        (Set.pi Set.univ (fun _ : Fin n => (Metric.eball x r)ᶜ)).indicator 1 s := by
  unfold OMA.S_mo_118415.residual
  by_cases hs : s ∈ Set.pi Set.univ (fun _ : Fin n => (Metric.eball x r)ᶜ)
  · rw [Set.indicator_of_mem hs]
    refine le_trans (iInf_le _ (fun _ => (0 : ℝ))) ?_
    simp
  · have : ∃ i, s i ∈ Metric.eball x r := by
      by_contra h
      push Not at h
      exact hs (fun i _ => h i)
    obtain ⟨i, hi⟩ := this
    refine le_trans (iInf_le _ (Pi.single i (1 : ℝ))) ?_
    have hsum : (∑ j, (Pi.single i (1 : ℝ) : Fin n → ℝ) j • s j) = s i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    rw [hsum]
    refine le_trans ?_ le_self_add
    have h1 : edist x (s i) < r := by
      rw [Metric.mem_eball, edist_comm] at hi
      exact hi
    exact pow_le_pow_left₀ bot_le h1.le 2

end OMA.P_mo_118415

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_118415.main := by
  intro d n μ hμ r
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ s, OMA.S_mo_118415.residual x s ∂(Measure.pi (fun _ : Fin n => μ)) ≤
        r ^ 2 + (edist x 0) ^ 2 * μ (Metric.eball x r)ᶜ ^ n := by
    intro x
    refine le_trans (lintegral_mono (OMA.P_mo_118415.pointwise x r)) ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ ((measurable_one).indicator
        (MeasurableSet.univ_pi (fun _ => Metric.isOpen_eball.measurableSet.compl)))]
    rw [lintegral_indicator_one
      (MeasurableSet.univ_pi (fun _ => Metric.isOpen_eball.measurableSet.compl))]
    rw [Measure.pi_pi]
    simp
  refine le_trans (lintegral_mono hinner) ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
