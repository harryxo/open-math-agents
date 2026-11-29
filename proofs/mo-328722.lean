import OMAStatements.S_mo_328722
import Mathlib

open MeasureTheory Set

namespace OMA.P_mo_328722

private theorem factor_kernel (f : ℝ → ℝ) (a b x : ℝ) :
    (∫ y in Ioo a b, Real.exp (x - y) * f y) =
      Real.exp x * (∫ y in Ioo a b, Real.exp (-y) * f y) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y ↦ by
    change Real.exp (x - y) * f y = Real.exp x * (Real.exp (-y) * f y)
    rw [sub_eq_add_neg, Real.exp_add, mul_assoc]

private theorem affine_moment {a b : ℝ} (hab : a < b) (c : ℝ) :
    (∫ y in Ioo a b, Real.exp (-y) * (1 + c * Real.exp y)) =
      Real.exp (-a) - Real.exp (-b) + c * (b - a) := by
  calc
    (∫ y in Ioo a b, Real.exp (-y) * (1 + c * Real.exp y)) =
        ∫ y in Ioo a b, Real.exp (-y) + c := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y ↦ by
        have hy : Real.exp (-y) * Real.exp y = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc
          Real.exp (-y) * (1 + c * Real.exp y) =
              Real.exp (-y) + c * (Real.exp (-y) * Real.exp y) := by ring
          _ = Real.exp (-y) + c := by rw [hy, mul_one]
    _ = Real.exp (-a) - Real.exp (-b) + c * (b - a) := by
      rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hab.le]
      have hcont : Continuous (fun y : ℝ ↦ Real.exp (-y)) :=
        Real.continuous_exp.comp continuous_neg
      have hconst : Continuous (fun _ : ℝ ↦ c) := continuous_const
      have hsum : (∫ y in a..b, Real.exp (-y) + c) =
          (∫ y in a..b, Real.exp (-y)) + (∫ _ in a..b, c) :=
        intervalIntegral.integral_add (hcont.intervalIntegrable a b) (hconst.intervalIntegrable a b)
      rw [hsum, intervalIntegral.integral_comp_neg Real.exp, integral_exp,
        intervalIntegral.integral_const]
      simp [smul_eq_mul, mul_comm]

end OMA.P_mo_328722

theorem OMA.solution : type_of% @OMA.S_mo_328722.main := by
  intro a b lam p hab _
  let A := Real.exp (-a) - Real.exp (-b)
  have hA : 0 < A := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hab))
  have hlen : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  constructor
  · rintro ⟨f, _, hf⟩ hcrit
    let m := ∫ y in Ioo a b, Real.exp (-y) * f y
    have hrep : f =ᵐ[volume.restrict (Ioo a b)] fun x ↦ 1 + (lam * m) * Real.exp x := by
      filter_upwards [hf] with x hx
      rw [OMA.P_mo_328722.factor_kernel] at hx
      change f x - lam * (Real.exp x * m) = 1 at hx
      change f x = 1 + (lam * m) * Real.exp x
      linear_combination hx
    have hm : m = A + (lam * m) * (b - a) := by
      calc
        m = ∫ y in Ioo a b, Real.exp (-y) * (1 + (lam * m) * Real.exp y) :=
          integral_congr_ae (hrep.mono fun y hy ↦ congrArg (Real.exp (-y) * ·) hy)
        _ = A + (lam * m) * (b - a) := OMA.P_mo_328722.affine_moment hab (lam * m)
    have hmul : lam * (b - a) = 1 := by
      rw [hcrit, one_div, inv_mul_cancel₀ hlen]
    have hm' : m = A + m := by
      calc
        m = A + (lam * m) * (b - a) := hm
        _ = A + (lam * (b - a)) * m := by ring
        _ = A + m := by rw [hmul, one_mul]
    linarith only [hm', hA]
  · intro hlam
    let d := 1 - lam * (b - a)
    have hd : d ≠ 0 := by
      intro hzero
      apply hlam
      apply (eq_div_iff hlen).2
      change 1 - lam * (b - a) = 0 at hzero
      linear_combination -hzero
    let c := (lam * A) / d
    have hc : c = lam * (A + c * (b - a)) := by
      have hcd : c * (1 - lam * (b - a)) = lam * A := div_mul_cancel₀ _ hd
      linear_combination hcd
    refine ⟨fun x ↦ 1 + c * Real.exp x, ?_, ?_⟩
    · have hcont : Continuous (fun x : ℝ ↦ 1 + c * Real.exp x) := by fun_prop
      refine MemLp.of_bound hcont.aestronglyMeasurable (1 + |c| * Real.exp b) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      calc
        ‖1 + c * Real.exp x‖ ≤ ‖(1 : ℝ)‖ + ‖c * Real.exp x‖ := norm_add_le _ _
        _ = 1 + |c| * Real.exp x := by
          simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
        _ ≤ 1 + |c| * Real.exp b :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr hx.2.le) (abs_nonneg c))
    · filter_upwards [] with x
      rw [OMA.P_mo_328722.factor_kernel, OMA.P_mo_328722.affine_moment hab]
      linear_combination Real.exp x * hc
