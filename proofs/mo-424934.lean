import OMAStatements.S_mo_424934
import Mathlib

open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace NNReal

namespace OMA.P_mo_424934

universe u v

variable {X : Type u} {H : Type v}
  [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ] {P : Measure X}

theorem adjoint_eq_kernel (J : H →L[ℝ] Lp ℝ 2 P)
    (hJ : ∀ f : H, (J f : X → ℝ) =ᵐ[P] (f : X → ℝ))
    (T : Lp ℝ 2 P →L[ℝ] H)
    (hT : ∀ (f : Lp ℝ 2 P) (x : X),
      (T f) x = ∫ y, RKHS.kernel H x y (1 : ℝ) * f y ∂P) :
    J.adjoint = T := by
  apply ContinuousLinearMap.ext
  intro f
  apply RKHS.ext
  intro x
  calc
    (J.adjoint f) x = ⟪RKHS.kerFun H x (1 : ℝ), J.adjoint f⟫_ℝ := by
      rw [RKHS.kerFun_inner, Real.inner_apply, one_mul]
    _ = ⟪J (RKHS.kerFun H x (1 : ℝ)), f⟫_ℝ := J.adjoint_inner_right _ _
    _ = ∫ y, RKHS.kernel H x y (1 : ℝ) * f y ∂P := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hJ (RKHS.kerFun H x (1 : ℝ))] with y hy
      rw [Real.inner_apply]
      change (J (RKHS.kerFun H x (1 : ℝ))) y * f y = _
      rw [hy]
      congr 1
      rw [← RKHS.kerFun_apply]
      calc
        (RKHS.kerFun H x (1 : ℝ)) y =
            ⟪RKHS.kerFun H y (1 : ℝ), RKHS.kerFun H x (1 : ℝ)⟫_ℝ := by
          rw [RKHS.kerFun_inner, Real.inner_apply, one_mul]
        _ = (RKHS.kerFun H y (1 : ℝ)) x := by
          rw [real_inner_comm, RKHS.kerFun_inner, Real.inner_apply, one_mul]
    _ = (T f) x := (hT f x).symm

theorem finite_of_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (J : H →L[ℝ] E)
    (hcompact : IsCompactOperator (J.adjoint : E → H)) (C : ℝ) (hC : 0 < C)
    (hlower : ∀ f : H, ‖f‖ ≤ C * ‖J f‖) :
    FiniteDimensional ℝ H := by
  let S := J.adjoint.comp J
  have hS : IsCompactOperator (S : H → H) := hcompact.comp_clm J
  let K : ℝ≥0 := ⟨C ^ 2, sq_nonneg C⟩
  have hbound (f : H) : ‖f‖ ≤ K * ‖S f‖ := by
    by_cases hf : f = 0
    · simp [hf]
    have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
    have hs : ‖J f‖ ^ 2 ≤ ‖S f‖ * ‖f‖ := by
      have heq : ⟪S f, f⟫_ℝ = ‖J f‖ ^ 2 := by
        change ⟪J.adjoint (J f), f⟫_ℝ = ‖J f‖ ^ 2
        rw [J.adjoint_inner_left, real_inner_self_eq_norm_sq]
      rw [← heq]
      exact real_inner_le_norm _ _
    apply (mul_le_mul_iff_of_pos_right hfn).mp
    calc
      ‖f‖ * ‖f‖ ≤ (C * ‖J f‖) ^ 2 := by
        rw [← sq]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).2 (hlower f)
      _ = C ^ 2 * ‖J f‖ ^ 2 := by rw [mul_pow]
      _ ≤ C ^ 2 * (‖S f‖ * ‖f‖) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = (K * ‖S f‖) * ‖f‖ := by
        change C ^ 2 * (‖S f‖ * ‖f‖) = (C ^ 2 * ‖S f‖) * ‖f‖
        rw [mul_assoc]
  have hemb := (S.antilipschitz_of_bound hbound).isClosedEmbedding S.uniformContinuous
  let B := Metric.closedBall (0 : H) 1
  have hpre : IsCompact (S ⁻¹' closure (S '' B)) :=
    hemb.isCompact_preimage (hS.isCompact_closure_image_closedBall (f := S.toLinearMap) 1)
  have hBall : IsCompact B :=
    hpre.of_isClosed_subset Metric.isClosed_closedBall fun x hx =>
      subset_closure ⟨x, hx, rfl⟩
  exact FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one hBall

end OMA.P_mo_424934

theorem OMA.solution : type_of% @OMA.S_mo_424934.main := by
  intro X H _ _ _ _ _ P _ J hJ hj T hT hcompact
  constructor
  · rintro ⟨C, hC, hbound⟩
    have hAdj := OMA.P_mo_424934.adjoint_eq_kernel J hJ T hT
    exact OMA.P_mo_424934.finite_of_lower_bound J (hAdj.symm ▸ hcompact) C hC hbound
  · intro hfin
    obtain ⟨K, hK, hbound⟩ :=
      J.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hj)
    refine ⟨K, by exact_mod_cast hK, ?_⟩
    intro f
    simpa [dist_eq_norm] using hbound.le_mul_dist f 0
