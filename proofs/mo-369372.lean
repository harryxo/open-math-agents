import OMAStatements.S_mo_369372
import Mathlib

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_369372.main := by
  intro T hT f hf p hp C hdecay
  rw [continuous_iff_continuousAt]
  intro t
  let a : ℝ := |t| + 1
  let R : ℝ := 2 * a / T
  have ha : 0 < a := by dsimp [a]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hout : ∀ᶠ x : ℝ in cocompact ℝ, R < |x| := by
    filter_upwards [(isCompact_Icc (a := -R) (b := R)).compl_mem_cocompact] with x hx
    exact lt_of_not_ge fun h => hx (abs_le.mp h)
  have hu : Summable (fun n : ℤ => (C / (T / 2) ^ p) * |(n : ℝ)| ^ (-p)) :=
    (Real.summable_abs_int_rpow hp).mul_left _
  have hbound : ∀ᶠ n : ℤ in cofinite, ∀ x ∈ Ioo (-a) a,
      ‖f (x - (n : ℝ) * T)‖ ≤ (C / (T / 2) ^ p) * |(n : ℝ)| ^ (-p) := by
    filter_upwards [Int.tendsto_coe_cofinite.eventually hout] with n hn
    intro x hx
    have hxa : |x| ≤ a := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    have hnT : 2 * a ≤ |(n : ℝ)| * T := (div_le_iff₀ hT).mp hn.le
    have htri := abs_sub_abs_le_abs_sub ((n : ℝ) * T) x
    rw [abs_mul, abs_of_pos hT, abs_sub_comm ((n : ℝ) * T) x] at htri
    have hlow : T / 2 * |(n : ℝ)| ≤ |x - (n : ℝ) * T| := by linarith
    have hbase : 0 < T / 2 * |(n : ℝ)| :=
      mul_pos (by positivity) (hR.trans hn)
    have hpow := Real.rpow_le_rpow hbase.le hlow (by linarith : 0 ≤ p)
    calc
      ‖f (x - (n : ℝ) * T)‖ ≤ C / (T / 2 * |(n : ℝ)|) ^ p := by
        rw [Real.norm_eq_abs, le_div_iff₀ (Real.rpow_pos_of_pos hbase _), mul_comm]
        exact (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)).trans (hdecay _)
      _ = (C / (T / 2) ^ p) * |(n : ℝ)| ^ (-p) := by
        rw [Real.mul_rpow (by positivity) (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]
        simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
  have hsum := tendstoUniformlyOn_tsum_of_cofinite_eventually hu hbound
  have hcontinuous := hsum.continuousOn (Frequently.of_forall fun s =>
    continuousOn_finsetSum s fun n _ => (hf.comp (by fun_prop)).continuousOn)
  exact hcontinuous.continuousAt (isOpen_Ioo.mem_nhds
    ⟨by dsimp [a]; linarith [neg_abs_le t], by dsimp [a]; linarith [le_abs_self t]⟩)
