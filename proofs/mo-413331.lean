import OMAStatements.S_mo_413331
import Mathlib

namespace OMA.P_mo_413331

open OMA.S_mo_413331

private theorem extend_of_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] (v : F →ₗ[ℂ] E) (g : F →ₗ[ℂ] ℂ)
    (h : ∀ x, ‖g x‖ ≤ ‖v x‖) :
    ∃ f : E →L[ℂ] ℂ, ‖f‖ ≤ 1 ∧ ∀ x, f (v x) = g x := by
  have hker : LinearMap.ker v ≤ LinearMap.ker g := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact norm_le_zero_iff.mp (by simpa [hx] using h x)
  let ψ : LinearMap.range v →ₗ[ℂ] ℂ :=
    ((LinearMap.ker v).liftQ g hker).comp v.quotKerEquivRange.symm.toLinearMap
  have hEval (x : F) (hx : v x ∈ LinearMap.range v) : ψ ⟨v x, hx⟩ = g x := by
    simp [ψ, LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply]
  have hBound (y : LinearMap.range v) : ‖ψ y‖ ≤ 1 * ‖y‖ := by
    obtain ⟨x, hx⟩ := y.property
    have hx' : v x ∈ LinearMap.range v := ⟨x, rfl⟩
    have hy : y = ⟨v x, hx'⟩ := Subtype.ext hx.symm
    have hψ : ψ y = g x := (congrArg ψ hy).trans (hEval x hx')
    rw [hψ, one_mul]
    change ‖g x‖ ≤ ‖(y : E)‖
    rw [← hx]
    exact h x
  let ψc := ψ.mkContinuous 1 hBound
  obtain ⟨f, hExtension, hNorm⟩ := exists_extension_norm_eq (LinearMap.range v) ψc
  refine ⟨f, hNorm.trans_le (ψ.mkContinuous_norm_le zero_le_one hBound), ?_⟩
  intro x
  exact (hExtension ⟨v x, ⟨x, rfl⟩⟩).trans (hEval x _)

variable {A : Type*} [CStarAlgebra A] {W : Submodule ℂ A}

private theorem contractive {f : A →L[ℂ] ℂ} (hf : ‖f‖ ≤ 1) (x : A) : ‖f x‖ ≤ ‖x‖ :=
  (f.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hf (norm_nonneg x))

private theorem admissible_of_state {f : A →L[ℂ] ℂ} (hf : StateVanishing W f) (a : A) :
    AdmissibleValue W a (f a) := by
  intro w hw c d
  simpa [map_add, map_smul, hf.1, hf.2.2 w hw, smul_eq_mul] using
    contractive hf.2.1 (w + c • (1 : A) + d • a)

private theorem state_of_admissible {a : A} {z : ℂ} (hz : AdmissibleValue W a z) :
    ∃ f : A →L[ℂ] ℂ, StateVanishing W f ∧ f a = z := by
  let v : W × (ℂ × ℂ) →ₗ[ℂ] A :=
    W.subtype.coprod ((LinearMap.toSpanSingleton ℂ A 1).coprod (LinearMap.toSpanSingleton ℂ A a))
  let g : W × (ℂ × ℂ) →ₗ[ℂ] ℂ :=
    (0 : W →ₗ[ℂ] ℂ).coprod (LinearMap.id.coprod (LinearMap.toSpanSingleton ℂ ℂ z))
  have h (x : W × (ℂ × ℂ)) : ‖g x‖ ≤ ‖v x‖ := by
    obtain ⟨w, c, d⟩ := x
    simpa [v, g, add_assoc, smul_eq_mul] using hz w w.property c d
  obtain ⟨f, hNorm, heval⟩ := extend_of_bound v g h
  have hone : f 1 = 1 := by simpa [v, g] using heval (0, 1, 0)
  have hzero (w : A) (hw : w ∈ W) : f w = 0 := by
    simpa [v, g] using heval ((⟨w, hw⟩ : W), 0, 0)
  have ha : f a = z := by simpa [v, g] using heval (0, 0, 1)
  exact ⟨f, ⟨hone, hNorm, hzero⟩, ha⟩

private theorem existence_criterion :
    (∃ f : A →L[ℂ] ℂ, StateVanishing W f) ↔ ∀ w ∈ W, 1 ≤ ‖(1 : A) - w‖ := by
  constructor
  · rintro ⟨f, hf⟩ w hw
    simpa [map_sub, hf.1, hf.2.2 w hw] using contractive hf.2.1 ((1 : A) - w)
  · intro h
    have hadmissible : AdmissibleValue W (0 : A) 0 := by
      intro w hw c d
      simp only [mul_zero, add_zero, smul_zero]
      by_cases hc : c = 0
      · simp [hc]
      · have hw' : -(c⁻¹ • w) ∈ W := W.neg_mem (W.smul_mem _ hw)
        have heq : c • ((1 : A) - -(c⁻¹ • w)) = w + c • (1 : A) := by
          rw [sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul, add_comm]
        rw [← heq, norm_smul]
        simpa using mul_le_mul_of_nonneg_left (h _ hw') (norm_nonneg c)
    obtain ⟨f, hf, _⟩ := state_of_admissible hadmissible
    exact ⟨f, hf⟩

private theorem uniqueness_criterion :
    (∃! f : A →L[ℂ] ℂ, StateVanishing W f) ↔ ∀ a : A, ∃! z, AdmissibleValue W a z := by
  constructor
  · rintro ⟨f, hf, hUnique⟩ a
    refine ⟨f a, admissible_of_state hf a, ?_⟩
    intro z hz
    obtain ⟨g, hg, hgz⟩ := state_of_admissible hz
    rw [← hgz, hUnique g hg]
  · intro h
    obtain ⟨z, hz, _⟩ := h 0
    obtain ⟨f, hf, _⟩ := state_of_admissible hz
    refine ⟨f, hf, fun g hg => ?_⟩
    ext a
    obtain ⟨y, _, hUnique⟩ := h a
    exact (hUnique _ (admissible_of_state hg a)).trans
      (hUnique _ (admissible_of_state hf a)).symm

end OMA.P_mo_413331

open OMA.P_mo_413331

theorem OMA.solution : type_of% @OMA.S_mo_413331.main := by
  intro A _ W _
  exact ⟨existence_criterion, uniqueness_criterion⟩
