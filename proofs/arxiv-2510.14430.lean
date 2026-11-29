import OMAStatements.S_arxiv_2510_14430
import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
open OMA.S_arxiv_2510_14430

namespace OMA.P_arxiv_2510_14430

private theorem pairWeight_nonneg {m : ℕ} {eigenvalues : Fin m → ℝ}
    (heigenvalues : ∀ i, 0 ≤ eigenvalues i) (y : Fin m → ℝ) (a b : Fin m) :
    0 ≤ pairWeight eigenvalues y a b := by
  unfold pairWeight
  have := heigenvalues a
  have := heigenvalues b
  positivity

private theorem abs_pairAverage_le {m : ℕ} {eigenvalues : Fin m → ℝ}
    (heigenvalues : ∀ i, 0 ≤ eigenvalues i) (y : Fin m → ℝ)
    (f : Fin m × Fin m → ℝ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ p, |f p| ≤ B) :
    |pairAverage eigenvalues y f| ≤ B := by
  have hw (p : Fin m × Fin m) : 0 ≤ pairWeight eigenvalues y p.1 p.2 :=
    pairWeight_nonneg heigenvalues y _ _
  have htotal : 0 ≤ weightTotal eigenvalues y := Finset.sum_nonneg fun p _ => hw p
  rw [pairAverage, abs_div, abs_of_nonneg htotal]
  by_cases hzero : weightTotal eigenvalues y = 0
  · simpa [hzero] using hB
  · apply (div_le_iff₀ (lt_of_le_of_ne htotal (Ne.symm hzero))).2
    calc
      |∑ p, pairWeight eigenvalues y p.1 p.2 * f p|
          ≤ ∑ p, |pairWeight eigenvalues y p.1 p.2 * f p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : Fin m × Fin m, pairWeight eigenvalues y p.1 p.2 * B := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [abs_mul, abs_of_nonneg (hw p)]
        exact mul_le_mul_of_nonneg_left (hf p) (hw p)
      _ = B * weightTotal eigenvalues y := by rw [weightTotal, ← Finset.sum_mul, mul_comm]

private theorem trace_bounded {m : ℕ} {eigenvalues : Fin m → ℝ} (heigenvalues : ∀ i, 0 ≤ eigenvalues i) :
    ∃ C : ℝ, ∀ y : Fin m → ℝ, ‖plsTrace eigenvalues y‖ ≤ C := by
  let B (i : Fin m) : ℝ := ∑ p, |cornerShrinkage eigenvalues i p|
  refine ⟨∑ i, (3 * B i + 2), fun y => ?_⟩
  rw [Real.norm_eq_abs, plsTrace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let l := pairAverage eigenvalues y (fun p => if i = p.1 ∨ i = p.2 then 1 else 0)
  let s := pairAverage eigenvalues y (cornerShrinkage eigenvalues i)
  change |(1 - 2 * l) * s + 2 * l| ≤ 3 * B i + 2
  have hl : |l| ≤ 1 := by
    apply abs_pairAverage_le heigenvalues y _ zero_le_one
    intro p
    split_ifs <;> norm_num
  have hB : 0 ≤ B i := Finset.sum_nonneg fun p _ => abs_nonneg _
  have hs : |s| ≤ B i := by
    apply abs_pairAverage_le heigenvalues y _ hB
    intro p
    exact Finset.single_le_sum (fun q _ => abs_nonneg (cornerShrinkage eigenvalues i q))
      (Finset.mem_univ p)
  have h2l : |2 * l| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have h3l : |1 - 2 * l| ≤ 3 := by
    calc
      |1 - 2 * l| ≤ |(1 : ℝ)| + |2 * l| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (1 : ℝ) (-(2 * l))
      _ ≤ 3 := by rw [abs_one]; linarith
  calc
    |(1 - 2 * l) * s + 2 * l| ≤ |(1 - 2 * l) * s| + |2 * l| := abs_add_le _ _
    _ ≤ 3 * B i + 2 := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul h3l hs (abs_nonneg _) (by norm_num)) h2l

private theorem weight_continuous {m : ℕ} (eigenvalues : Fin m → ℝ) (a b : Fin m) :
    Continuous (fun y => pairWeight eigenvalues y a b) := by
  unfold pairWeight
  fun_prop

private theorem total_continuous {m : ℕ} (eigenvalues : Fin m → ℝ) :
    Continuous (weightTotal eigenvalues) := by
  unfold weightTotal
  exact continuous_finsetSum _ fun p _ => weight_continuous eigenvalues p.1 p.2

private theorem average_numerator_continuous {m : ℕ} (eigenvalues : Fin m → ℝ)
    (f : Fin m × Fin m → ℝ) :
    Continuous (fun y => ∑ p, pairWeight eigenvalues y p.1 p.2 * f p) :=
  continuous_finsetSum _ fun p _ => (weight_continuous eigenvalues p.1 p.2).mul_const _

private theorem trace_measurable {m : ℕ} (eigenvalues : Fin m → ℝ) :
    Measurable (plsTrace eigenvalues) := by
  have h (f : Fin m × Fin m → ℝ) : Measurable (fun y => pairAverage eigenvalues y f) :=
    (average_numerator_continuous eigenvalues f).measurable.div (total_continuous eigenvalues).measurable
  unfold plsTrace
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_const.sub (measurable_const.mul (h _))).mul (h _)).add
    (measurable_const.mul (h _))

private theorem trace_continuousAt {m : ℕ} (eigenvalues y₀ : Fin m → ℝ)
    (h₀ : weightTotal eigenvalues y₀ ≠ 0) : ContinuousAt (plsTrace eigenvalues) y₀ := by
  have h (f : Fin m × Fin m → ℝ) : ContinuousAt (fun y => pairAverage eigenvalues y f) y₀ :=
    (average_numerator_continuous eigenvalues f).continuousAt.div (total_continuous eigenvalues).continuousAt h₀
  unfold plsTrace
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (((continuousAt_const.sub (continuousAt_const.mul (h _))).mul (h _)).add
    (continuousAt_const.mul (h _))).tendsto

private noncomputable def scale (i : Fin 3) : ℝ := 3 - (i.val : ℝ)
private noncomputable def center (i : Fin 3) : ℝ := if i = 0 then 0 else 1
private noncomputable def spectrum (i : Fin 3) : ℝ := (scale i)^2

private theorem center_total : weightTotal spectrum center = 72 := by
  simp only [weightTotal, Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num [pairWeight, spectrum, scale, center, Fin.ext_iff]

private theorem center_trace : plsTrace spectrum center = -7 := by
  simp only [plsTrace, pairAverage, center_total, Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num [pairWeight, cornerShrinkage, spectrum, scale, center, Fin.ext_iff]

private theorem scale_pos (i : Fin 3) : 0 < scale i := by
  exact sub_pos.mpr (Nat.cast_lt.mpr i.isLt)

private theorem scale_antitone : StrictAnti scale := by
  intro i j hij
  exact sub_lt_sub_left (Nat.cast_lt.mpr hij) 3

private theorem response_coordinate_ne_zero {σ : ℝ} (hσ : 0 < σ) (i : Fin 3) :
    ∀ᵐ z ∂standardNormalProduct 3, response scale center σ z i ≠ 0 := by
  let a := -center i / (σ * scale i)
  have hnull : gaussianReal 0 1 ({a} : Set ℝ) = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton a)
  have ha : ∀ᵐ x ∂gaussianReal 0 1, x ≠ a := by
    rw [ae_iff]
    simpa using hnull
  have hcoord : ∀ᵐ z ∂standardNormalProduct 3, z i ≠ a :=
    (measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 1) i).quasiMeasurePreserving.ae ha
  filter_upwards [hcoord] with z hz
  intro he
  apply hz
  apply (eq_div_iff (mul_ne_zero hσ.ne' (scale_pos i).ne')).2
  unfold response at he
  linarith

private theorem total_pos_of_pair {m : ℕ} (eigenvalues y : Fin m → ℝ)
    (hnonneg : ∀ i, 0 ≤ eigenvalues i) (a b : Fin m)
    (hpair : 0 < pairWeight eigenvalues y a b) : 0 < weightTotal eigenvalues y := by
  unfold weightTotal
  have hle := Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin m × Fin m)))
    (f := fun p => pairWeight eigenvalues y p.1 p.2)
    (fun p _ => pairWeight_nonneg hnonneg y p.1 p.2) (Finset.mem_univ (a, b))
  exact hpair.trans_le hle

private theorem total_ae_pos {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ z ∂standardNormalProduct 3, 0 < weightTotal spectrum (response scale center σ z) := by
  filter_upwards [response_coordinate_ne_zero hσ 1, response_coordinate_ne_zero hσ 2]
    with z h1 h2
  have hw : 0 < pairWeight spectrum (response scale center σ z) 1 2 := by
    have h11 : 0 < (response scale center σ z 1)^2 := sq_pos_of_ne_zero h1
    have h22 : 0 < (response scale center σ z 2)^2 := sq_pos_of_ne_zero h2
    have hp : 0 < spectrum 1 * spectrum 2 :=
      mul_pos (pow_pos (scale_pos 1) _) (pow_pos (scale_pos 2) _)
    have hd : 0 < (spectrum 1 - spectrum 2)^2 := by norm_num [spectrum, scale]
    exact mul_pos (mul_pos (mul_pos hp h11) h22) hd
  exact total_pos_of_pair spectrum (response scale center σ z) (fun i => sq_nonneg _) 1 2 hw

theorem gaussian_example :
    ∃ σ : ℝ, 0 < σ ∧
      (∀ᵐ z ∂standardNormalProduct 3, 0 < weightTotal spectrum (response scale center σ z)) ∧
      Integrable (fun z => plsTrace spectrum (response scale center σ z))
        (standardNormalProduct 3) ∧
      (∫ z, plsTrace spectrum (response scale center σ z) ∂standardNormalProduct 3) < 2 := by
  let μ := standardNormalProduct 3
  letI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin 3 => gaussianReal 0 1))
    infer_instance
  let σ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hσ : Tendsto σ atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  let F (n : ℕ) (z : Fin 3 → ℝ) := plsTrace spectrum (response scale center (σ n) z)
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    refine ((trace_measurable spectrum).comp ?_).aestronglyMeasurable
    unfold response
    fun_prop
  obtain ⟨C, hC⟩ := trace_bounded (eigenvalues := spectrum) (fun i => sq_nonneg _)
  have h_bound (n : ℕ) : ∀ᵐ z ∂μ, ‖F n z‖ ≤ C :=
    Filter.Eventually.of_forall fun z => hC _
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun n => F n z) atTop (𝓝 (plsTrace spectrum center)) := by
    refine Filter.Eventually.of_forall fun z => ?_
    have hresponse : Tendsto (fun n => response scale center (σ n) z) atTop (𝓝 center) := by
      refine tendsto_pi_nhds.2 fun i => ?_
      simpa [response] using tendsto_const_nhds.add ((hσ.mul_const (scale i)).mul_const (z i))
    have hzero : weightTotal spectrum center ≠ 0 := by rw [center_total]; norm_num
    exact (trace_continuousAt spectrum center hzero).tendsto.comp hresponse
  have hintegrable : Integrable (fun _ : Fin 3 → ℝ => C) μ := integrable_const _
  have hmean := tendsto_integral_of_dominated_convergence (μ := μ)
    (f := fun _ => plsTrace spectrum center) (fun _ => C)
    hF_meas hintegrable h_bound hlim
  rw [integral_const, probReal_univ, one_smul, center_trace] at hmean
  have hevent : ∀ᶠ n in atTop, (∫ z, F n z ∂μ) < 2 :=
    hmean.eventually (gt_mem_nhds (show (-7 : ℝ) < 2 by norm_num))
  obtain ⟨n, hn⟩ := hevent.exists
  have hnpos : 0 < σ n := by dsimp [σ]; positivity
  exact ⟨σ n, hnpos, total_ae_pos hnpos,
    hintegrable.mono' (hF_meas n) (h_bound n), hn⟩

end OMA.P_arxiv_2510_14430

open OMA.P_arxiv_2510_14430

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_14430.main := by
  obtain ⟨σ, hσ, htotal, hint, hlt⟩ := gaussian_example
  exact ⟨3, scale, center, σ, by norm_num, scale_pos, scale_antitone, hσ, htotal, hint, hlt⟩
