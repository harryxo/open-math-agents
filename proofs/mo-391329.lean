import OMAStatements.S_mo_391329
import Mathlib

open MeasureTheory Filter

namespace OMA.P_mo_391329

open OMA.S_mo_391329

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private theorem phase_full (n : ℤ) : phase ((n : ℝ) * (2 * Real.pi)) = 1 := by
  unfold phase
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I n using 1 <;> ring

private theorem phase_neg_pi : phase (-Real.pi) = -1 := by
  simpa [phase, neg_mul] using Complex.exp_neg_pi_mul_I

private theorem term_summable (f : ℤ → ℂ) (hf : Summable fun j => ‖f j‖) (θ : ℝ) :
    Summable fun j => term f j θ := by
  apply Summable.of_norm
  simpa only [term, norm_mul, phase_norm, one_mul] using hf

private noncomputable def parityIndex : ℤ ⊕ ℤ ≃ ℤ :=
  Equiv.ofBijective (Sum.elim (fun j : ℤ => 2 * j) (fun j : ℤ => 2 * j + 1)) (by
    constructor
    · intro a b h
      cases a <;> cases b <;> simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
        first | omega | congr 1 <;> omega
    · intro j
      by_cases h : j % 2 = 0
      · exact ⟨Sum.inl (j / 2), by change 2 * (j / 2) = j; omega⟩
      · exact ⟨Sum.inr (j / 2), by change 2 * (j / 2) + 1 = j; omega⟩)

private theorem split_transform (f : ℤ → ℂ) (hf : Summable fun j => ‖f j‖) (θ : ℝ) :
    transform f θ = evenPart f θ + oddPart f θ := by
  have hs := term_summable f hf θ
  have hEven : Summable fun j : ℤ => term f (2 * j) θ :=
    hs.comp_injective (fun a b h => by omega)
  have hOdd : Summable fun j : ℤ => term f (2 * j + 1) θ :=
    hs.comp_injective (fun a b h => by omega)
  calc
    transform f θ = ∑' j : ℤ ⊕ ℤ, term f (parityIndex j) θ :=
      (parityIndex.tsum_eq (fun j => term f j θ)).symm
    _ = evenPart f θ + oddPart f θ :=
      Summable.tsum_sum (f := fun j => term f (parityIndex j) θ) hEven hOdd

private theorem term_shift (f : ℤ → ℂ) (j : ℤ) (θ d : ℝ) :
    term f j (θ + d) = phase (-(j : ℝ) / 2 * d) * term f j θ := by
  unfold term
  rw [mul_add, phase_add]
  ring

private theorem periodic_transform (f : ℤ → ℂ) :
    Function.Periodic (transform f) (4 * Real.pi) := by
  intro θ
  unfold transform
  apply tsum_congr
  intro j
  rw [term_shift]
  have h : -(j : ℝ) / 2 * (4 * Real.pi) = ((-j : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h, phase_full, one_mul]

private theorem periodic_even (f : ℤ → ℂ) :
    Function.Periodic (evenPart f) (2 * Real.pi) := by
  intro θ
  unfold evenPart
  apply tsum_congr
  intro j
  rw [term_shift]
  have h : -((2 * j : ℤ) : ℝ) / 2 * (2 * Real.pi) =
      ((-j : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h, phase_full, one_mul]

private theorem antiperiodic_odd (f : ℤ → ℂ) (θ : ℝ) :
    oddPart f (θ + 2 * Real.pi) = -oddPart f θ := by
  unfold oddPart
  rw [← tsum_neg]
  apply tsum_congr
  intro j
  rw [term_shift]
  have h : -((2 * j + 1 : ℤ) : ℝ) / 2 * (2 * Real.pi) =
      ((-j : ℤ) : ℝ) * (2 * Real.pi) + (-Real.pi) := by
    push_cast
    ring
  rw [h, phase_add, phase_full, phase_neg_pi, one_mul, neg_one_mul]

private theorem integral_phase (n : ℤ) :
    (∫ x in 0..(4 * Real.pi), phase ((n : ℝ) / 2 * x)) =
      if n = 0 then ((4 * Real.pi : ℝ) : ℂ) else 0 := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [phase]
  · let c : ℂ := (n : ℂ) / 2 * Complex.I
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hc : c ≠ 0 := mul_ne_zero (div_ne_zero hnC (by norm_num)) Complex.I_ne_zero
    have heq : (fun x : ℝ => phase ((n : ℝ) / 2 * x)) =
        (fun x : ℝ => Complex.exp (c * x)) := by
      funext x
      unfold phase c
      push_cast
      congr 1
      ring
    have hEnd : Complex.exp (c * ((4 * Real.pi : ℝ) : ℂ)) = 1 := by
      calc
        _ = phase ((n : ℝ) * (2 * Real.pi)) := by
          unfold phase c
          push_cast
          congr 1
          ring
        _ = 1 := phase_full n
    rw [heq, integral_exp_mul_complex hc, hEnd, if_neg hn]
    simp

private theorem inverse_transform (f : ℤ → ℂ) (hf : Summable fun j => ‖f j‖) (m : ℤ) :
    ((4 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ θ in 0..(4 * Real.pi), phase ((m : ℝ) / 2 * θ) * transform f θ) = f m := by
  classical
  let g (j : ℤ) (θ : ℝ) := phase (((m - j : ℤ) : ℝ) / 2 * θ) * f j
  have hg (j : ℤ) (θ : ℝ) : g j θ = phase ((m : ℝ) / 2 * θ) * term f j θ := by
    unfold g term
    rw [← mul_assoc, ← phase_add]
    congr 2
    push_cast
    ring
  have hgsum (θ : ℝ) : HasSum (fun j => g j θ)
      (phase ((m : ℝ) / 2 * θ) * transform f θ) := by
    simpa only [hg, transform] using
      (term_summable f hf θ).hasSum.mul_left (phase ((m : ℝ) / 2 * θ))
  have hIntegral : HasSum (fun j => ∫ θ in 0..(4 * Real.pi), g j θ)
      (∫ θ in 0..(4 * Real.pi), phase ((m : ℝ) / 2 * θ) * transform f θ) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun j _ => ‖f j‖) (fun j => ?_) (fun j => ?_) ?_ intervalIntegrable_const ?_
    · apply Continuous.aestronglyMeasurable
      unfold g phase
      fun_prop
    · exact Eventually.of_forall fun θ _ => by
        simp only [g, norm_mul, phase_norm, one_mul, le_refl]
    · exact Eventually.of_forall fun _ _ => hf
    · exact Eventually.of_forall fun θ _ => hgsum θ
  have hcoeff (j : ℤ) : (∫ θ in 0..(4 * Real.pi), g j θ) =
      if j = m then ((4 * Real.pi : ℝ) : ℂ) * f m else 0 := by
    simp only [g, intervalIntegral.integral_mul_const, integral_phase]
    by_cases h : j = m
    · subst j
      simp
    · simp [h, sub_ne_zero.mpr (Ne.symm h)]
  rw [← hIntegral.tsum_eq, tsum_eq_single m, hcoeff, if_pos rfl, ← mul_assoc]
  · have h : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show 4 * Real.pi ≠ 0 by positivity)
    rw [inv_mul_cancel₀ h, one_mul]
  · intro j hj
    simp [hcoeff, hj]

end OMA.P_mo_391329

theorem OMA.solution : type_of% @OMA.S_mo_391329.main := by
  intro f hf
  exact ⟨OMA.P_mo_391329.split_transform f hf, OMA.P_mo_391329.periodic_transform f,
    OMA.P_mo_391329.periodic_even f, OMA.P_mo_391329.antiperiodic_odd f,
    OMA.P_mo_391329.inverse_transform f hf⟩
