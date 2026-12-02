import OMAStatements.S_mo_447497
import Mathlib

namespace OMA.P_mo_447497

open OMA.S_mo_447497

private theorem additiveCharacter_eq_zero (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f ({0}ᶜ : Set ℂ))
    (hadd : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → f (z * w) = f z + f w)
    (z : ℂ) (hz : z ≠ 0) : f z = 0 := by
  let g : ℂ → ℂ := f ∘ Complex.exp
  have hgAdd (x y : ℂ) : g (x + y) = g x + g y := by
    change f (Complex.exp (x + y)) = _
    rw [Complex.exp_add]
    exact hadd _ _ (Complex.exp_ne_zero x) (Complex.exp_ne_zero y)
  have hg0 : g 0 = 0 := by
    have h := hgAdd 0 0
    rw [zero_add] at h
    linear_combination -h
  have hgDiff (x : ℂ) : DifferentiableAt ℂ g x :=
    ((hf (Complex.exp x) (by simp)).comp analyticAt_cexp).differentiableAt
  have hgDeriv (x : ℂ) : HasDerivAt g (deriv g 0) x := by
    have h₀ : HasDerivAt g (deriv g 0) (x - x) := by
      simpa using (hgDiff 0).hasDerivAt
    apply ((h₀.comp_sub_const x x).add_const (g x)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun y => by
      change g y = g (y - x) + g x
      rw [← hgAdd, sub_add_cancel]
  let h : ℂ → ℂ := fun x => g x - deriv g 0 * x
  have hh (x : ℂ) : HasDerivAt h 0 x := by
    simpa only [h, mul_one, sub_self] using
      (hgDeriv x).fun_sub ((hasDerivAt_id' x).const_mul (deriv g 0))
  have hgLinear (x : ℂ) : g x = deriv g 0 * x := by
    have hx := is_const_of_deriv_eq_zero (fun x => (hh x).differentiableAt)
      (fun x => (hh x).deriv) x 0
    exact sub_eq_zero.mp (by simpa [h, hg0] using hx)
  -- The exponential has a nonzero period, so the linear function g vanishes.
  let p : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hp : p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hgPeriod : g p = 0 := by
    rw [← hg0]
    simp [g, p, Complex.exp_two_pi_mul_I]
  have hSlope : deriv g 0 = 0 :=
    (mul_eq_zero.mp ((hgLinear p).symm.trans hgPeriod)).resolve_right hp
  have hlog := hgLinear (Complex.log z)
  simpa [g, Complex.exp_log hz, hSlope] using hlog

theorem coefficients_eq (n : ℕ) (f g : ℕ → ℂ → ℂ)
    (hf : IsEndomorphism n f) (hg : IsEndomorphism n g)
    (hred : ∀ z : ℂ, z ≠ 0 → f 0 z = g 0 z) :
    ∀ k ≤ n, ∀ z : ℂ, z ≠ 0 → f k z = g k z := by
  obtain ⟨hfAnalytic, hfOne, _, hfMul₀, hfMul⟩ := hf
  obtain ⟨hgAnalytic, _, _, _, hgMul⟩ := hg
  have hfNe (z : ℂ) (hz : z ≠ 0) : f 0 z ≠ 0 := by
    intro h
    have hp := hfMul₀ z z⁻¹ hz (inv_ne_zero hz)
    rw [mul_inv_cancel₀ hz, hfOne, h, zero_mul] at hp
    exact one_ne_zero hp
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hkPos
    · exact hred
    let d : ℂ → ℂ := fun z => (f k z - g k z) / f 0 z
    have hdAnalytic : AnalyticOnNhd ℂ d ({0}ᶜ : Set ℂ) := by
      intro z hz
      exact ((hfAnalytic k hk z hz).sub (hgAnalytic k hk z hz)).div
        (hfAnalytic 0 (Nat.zero_le n) z hz) (hfNe z (by simpa using hz))
    have hdAdd (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
        d (z * w) = d z + d w := by
      have hs : (∑ j ∈ Finset.Ioo 0 k, f j z * f (k - j) w) =
          ∑ j ∈ Finset.Ioo 0 k, g j z * g (k - j) w := by
        apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨hjPos, hjLt⟩ := Finset.mem_Ioo.mp hj
        have hSub : k - j < k := by omega
        rw [ih j hjLt (hjLt.le.trans hk) z hz, ih (k - j) hSub (hSub.le.trans hk) w hw]
      dsimp [d]
      rw [hfMul k hkPos hk z w hz hw, hgMul k hkPos hk z w hz hw,
        hfMul₀ z w hz hw, ← hred z hz, ← hred w hw, ← hs]
      field_simp [hfNe z hz, hfNe w hw]
      ring
    intro z hz
    have hd : d z = 0 := additiveCharacter_eq_zero d hdAnalytic hdAdd z hz
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hd).resolve_right (hfNe z hz))

end OMA.P_mo_447497

theorem OMA.solution : type_of% @OMA.S_mo_447497.main := by
  exact OMA.P_mo_447497.coefficients_eq
