import OMAStatements.S_mo_344423
import Mathlib

open OMA.S_mo_344423

theorem OMA.solution : type_of% @OMA.S_mo_344423.main := by
  intro n hn p γ hp _
  constructor
  · rintro ⟨lower, upper, hLowerPos, hLowerUpper, hBounds⟩
    by_contra hγ
    let α : ℝ := p - 2 + γ
    have hα : α ≠ 0 := by
      intro h
      apply hγ
      dsimp [α] at h
      linarith
    have hb : 0 < upper + 1 := by linarith
    let r : ℝ := (upper + 1) ^ α⁻¹
    have hr : 0 < r := Real.rpow_pos_of_pos hb _
    have hrPow : r ^ α = upper + 1 := by
      dsimp [r]
      rw [← Real.rpow_mul hb.le, inv_mul_cancel₀ hα, Real.rpow_one]
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    have hyNorm : ‖r • e‖ = r := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, he, mul_one]
    have hy : r • e ≠ 0 := norm_pos_iff.mp (by rw [hyNorm]; exact hr)
    have hInner : inner ℝ (r • e) e = r := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]
      ring
    have hForm : weightedForm p γ (r • e) e = (upper + 1) * (p - 1) := by
      unfold weightedForm
      rw [hyNorm, hInner, he, div_self hr.ne']
      change r ^ α * ((1 : ℝ) ^ 2 + (p - 2) * (1 : ℝ) ^ 2) = _
      rw [hrPow]
      ring
    have hUpper := (hBounds (r • e) hy e).2
    rw [hForm, he, one_pow, mul_one] at hUpper
    have hLower : upper + 1 ≤ (upper + 1) * (p - 1) := by
      calc
        upper + 1 = (upper + 1) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hb.le
    have hContr := hLower.trans hUpper
    linarith
  · intro hγ
    have hExponent : p - 2 + γ = 0 := by linarith
    have hp' : 0 ≤ p - 2 := by linarith
    refine ⟨1, p - 1, by norm_num, by linarith, ?_⟩
    intro y hy z
    have hyNorm := norm_pos_iff.mpr hy
    have hAbs : |inner ℝ y z / ‖y‖| ≤ ‖z‖ := by
      rw [abs_div, abs_of_pos hyNorm, div_le_iff₀ hyNorm]
      simpa only [mul_comm] using abs_real_inner_le_norm y z
    have hSquare : (inner ℝ y z / ‖y‖) ^ 2 ≤ ‖z‖ ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg z)).mpr hAbs
      simpa only [sq_abs] using h
    simp only [weightedForm, hExponent, Real.rpow_zero, one_mul]
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hp' (sq_nonneg _))
    · calc
        _ ≤ ‖z‖ ^ 2 + (p - 2) * ‖z‖ ^ 2 :=
          add_le_add_right (mul_le_mul_of_nonneg_left hSquare hp') _
        _ = _ := by ring
