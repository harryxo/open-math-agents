import OMAStatements.S_mo_322988
import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.P_mo_322988

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def fairCoin : Measure Bool := bernoulliMeasure false true half

private theorem fairCoin_isProbability : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

private def coinSign (b : Bool) : ℝ := if b then 1 else -1

private def process (t : ℤ) : Bool → ℝ := if t = 2 then -coinSign else coinSign

private theorem process_memLp (t : ℤ) : MemLp (process t) 2 fairCoin := by
  haveI : IsProbabilityMeasure fairCoin := fairCoin_isProbability
  refine MemLp.of_bound (measurable_of_finite (process t)).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun b => by
    by_cases h : t = 2 <;> cases b <;> norm_num [process, h, coinSign, Pi.neg_apply, Real.norm_eq_abs]

private theorem sign_variance : covariance coinSign coinSign fairCoin = 1 := by
  have mean_zero : (∫ b, coinSign b ∂fairCoin) = 0 := by
    rw [fairCoin, integral_bernoulliMeasure]
    norm_num [half, coinSign, smul_eq_mul]
  rw [covariance, mean_zero, fairCoin, integral_bernoulliMeasure]
  norm_num [half, coinSign, smul_eq_mul]

private theorem sign_symmetry : fairCoin.map (-coinSign) = fairCoin.map coinSign := by
  have symmetric : unitInterval.symm half = half := by
    apply Subtype.ext
    norm_num [half, unitInterval.coe_symm_eq]
  rw [fairCoin, map_bernoulliMeasure, map_bernoulliMeasure]
  simp [bernoulliMeasure_def, symmetric, coinSign, Pi.neg_apply, add_comm]

end OMA.P_mo_322988

open OMA.S_mo_322988 OMA.P_mo_322988 in
theorem OMA.solution : type_of% @OMA.S_mo_322988.main := by
  constructor
  · intro Ω _ μ X _ _ hUniform i j k l hDiag
    let t : ℤ := (k.val : ℤ) - i.val
    have hi : t + (i.val : ℤ) = k.val := by dsimp [t]; omega
    have hj : t + (j.val : ℤ) = l.val := by dsimp [t]; omega
    calc
      windowCovariance μ X 0 i j = windowCovariance μ X t i j :=
        congrFun (congrFun (hUniform t).symm i) j
      _ = windowCovariance μ X 0 k l := by
        simp only [windowCovariance, hi, hj, zero_add]
  · refine ⟨Bool, inferInstance, fairCoin, process, 1, fairCoin_isProbability,
      zero_lt_one, ?_, ?_⟩
    · intro t
      refine ⟨process_memLp t, ?_, ?_⟩
      · by_cases h : t = 2 <;>
          simp [process, h, covariance_neg_left, covariance_neg_right, sign_variance]
      · by_cases h : t = 2
        · simpa [process, h] using sign_symmetry
        · simp [process, h]
    · intro h
      have entries := h 0 1 1 2 (by decide)
      change covariance (process 0) (process 1) fairCoin =
        covariance (process 1) (process 2) fairCoin at entries
      norm_num [process, covariance_neg_right, sign_variance] at entries
