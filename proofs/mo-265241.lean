import OMAStatements.S_mo_265241
import Mathlib

open Filter Metric Set OMA.S_mo_265241
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_265241.main := by
  intro n G z hOpen hConnected _hBounded hz _hHomogeneous hCircle f hf hInvariant
  have rotationInvariant (a : ℂ) (ha : ‖a‖ = 1) (x : Space n) (hx : x ∈ G) :
      f (OMA.S_mo_265241.rotation z a x) = f x := by
    have ha₀ : a ≠ 0 := by
      rintro rfl
      simp at ha
    have haInv : ‖a⁻¹‖ = 1 := by simp [norm_inv, ha]
    have hDiff (b : ℂ) : Differentiable ℂ (OMA.S_mo_265241.rotation z b) := by
      unfold OMA.S_mo_265241.rotation
      fun_prop
    have inverseRotation (b c : ℂ) (hbc : b * c = 1) (y : Space n) :
        OMA.S_mo_265241.rotation z b (OMA.S_mo_265241.rotation z c y) = y := by
      simp only [OMA.S_mo_265241.rotation, add_sub_cancel_left, smul_smul, hbc, one_smul]
      abel
    have hAuto : IsBiholomorphism G (OMA.S_mo_265241.rotation z a) := by
      exact ⟨hCircle a ha, (hDiff a).differentiableOn, OMA.S_mo_265241.rotation z a⁻¹,
        hCircle a⁻¹ haInv, (hDiff a⁻¹).differentiableOn,
        fun y _ ↦ inverseRotation _ _ (inv_mul_cancel₀ ha₀) y,
        fun y _ ↦ inverseRotation _ _ (mul_inv_cancel₀ ha₀) y⟩
    exact hInvariant _ hAuto (by simp [OMA.S_mo_265241.rotation]) x hx
  change EqOn f (fun _ ↦ f z) G
  refine hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hConnected hz ?_
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hOpen z hz
  filter_upwards [Metric.ball_mem_nhds z hr] with x hx
  let g : ℂ → ℂ := fun w ↦ f (OMA.S_mo_265241.rotation z w x)
  have hLine : Differentiable ℂ (fun w : ℂ ↦ OMA.S_mo_265241.rotation z w x) := by
    unfold OMA.S_mo_265241.rotation
    fun_prop
  have hMaps : MapsTo (fun w : ℂ ↦ OMA.S_mo_265241.rotation z w x) (closedBall 0 1) G := by
    intro w hw
    have hw' : ‖w‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hw
    have hx' : ‖x - z‖ < r := by simpa only [mem_ball, dist_eq_norm] using hx
    apply hBall
    change dist (OMA.S_mo_265241.rotation z w x) z < r
    rw [dist_eq_norm, OMA.S_mo_265241.rotation, add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans_lt hx'
  have hg : DifferentiableOn ℂ g (closedBall 0 1) :=
    hf.differentiableOn.comp hLine.differentiableOn hMaps
  have hMean : Real.circleAverage g 0 1 = g 0 := by
    apply DiffContOnCl.circleAverage
    rw [abs_one]
    exact hg.diffContOnCl_ball Subset.rfl
  have hAverage : Real.circleAverage g 0 1 = f x := by
    apply Real.circleAverage_const_on_circle
    intro w hw
    have hw' : ‖w‖ = 1 := by simpa only [mem_sphere, dist_zero_right, abs_one] using hw
    exact rotationInvariant w hw' x (hBall hx)
  calc
    f x = Real.circleAverage g 0 1 := hAverage.symm
    _ = g 0 := hMean
    _ = f z := by simp [g, OMA.S_mo_265241.rotation]
