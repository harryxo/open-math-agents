import OMAStatements.S_mo_387120
import Mathlib

open scoped InnerProductSpace
open OMA.S_mo_387120

namespace OMA.P_mo_387120

private theorem scaledNormBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : H →L[ℝ] H) (r q : ℝ) (x : H) (hx : ‖x‖ ^ 2 ≤ q) :
    r * ‖M x‖ ^ 2 ≤ (|r| * ‖M‖ ^ 2) * q := by
  have hm : ‖M x‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm x) 2
  calc
    r * ‖M x‖ ^ 2 ≤ |r| * ‖M x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    _ ≤ |r| * (‖M‖ ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hm (abs_nonneg _)
    _ = (|r| * ‖M‖ ^ 2) * ‖x‖ ^ 2 := (mul_assoc _ _ _).symm
    _ ≤ (|r| * ‖M‖ ^ 2) * q := mul_le_mul_of_nonneg_left hx (by positivity)

private theorem crossBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : ℝ) (x y : H) :
    -b * (⟪x, y⟫_ℝ + ⟪x, y⟫_ℝ) ≤ |b| * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  calc
    -b * (⟪x, y⟫_ℝ + ⟪x, y⟫_ℝ) = 2 * (-(b * ⟪x, y⟫_ℝ)) := by ring
    _ ≤ 2 * |b * ⟪x, y⟫_ℝ| := mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)
    _ = |b| * (2 * |⟪x, y⟫_ℝ|) := by rw [abs_mul]; ring
    _ ≤ |b| * (2 * (‖x‖ * ‖y‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) (by norm_num)) (abs_nonneg b)
    _ ≤ |b| * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

end OMA.P_mo_387120

open OMA.P_mo_387120

theorem OMA.solution : type_of% @OMA.S_mo_387120.main := by
  intro E F _ _ _ _ _ _ D A C L M hM a b c K κ hK hκ estimate gap
  let scale := κ⁻¹ + |a| * ‖M‖ ^ 2 + |b| + |c| * ‖M‖ ^ 2
  have hscale : 0 < scale := by
    dsimp [scale]
    positivity
  refine ⟨K / scale, div_pos hK hscale, ?_⟩
  intro h hh
  let x := A h
  let y := M (M (C h))
  let q := ‖x‖ ^ 2 + ‖y‖ ^ 2
  have hbase : ‖h‖ ^ 2 ≤ κ⁻¹ * q := by
    have hscaled := mul_le_mul_of_nonneg_left (gap h hh) (inv_nonneg.mpr hκ.le)
    rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at hscaled
    exact hscaled
  have ha := scaledNormBound M a q x (le_add_of_nonneg_right (sq_nonneg ‖y‖))
  have hc := scaledNormBound M c q y (le_add_of_nonneg_left (sq_nonneg ‖x‖))
  have hshift : ⟪M (M x), C h⟫_ℝ = ⟪x, y⟫_ℝ :=
    (hM (M x) (C h)).trans (hM x (M (C h)))
  have hupper : modifiedInner A C M a b c h h ≤ scale * q := by
    calc
      modifiedInner A C M a b c h h =
        ‖h‖ ^ 2 + a * ‖M x‖ ^ 2 -
          b * (⟪x, y⟫_ℝ + ⟪x, y⟫_ℝ) + c * ‖M y‖ ^ 2 := by
        simp only [modifiedInner, real_inner_self_eq_norm_sq]
        change ‖h‖ ^ 2 + a * ‖M x‖ ^ 2 -
          b * (⟪M (M x), C h⟫_ℝ + ⟪M (M x), C h⟫_ℝ) + c * ‖M y‖ ^ 2 = _
        rw [hshift]
      _ ≤ κ⁻¹ * q + (|a| * ‖M‖ ^ 2) * q + |b| * q + (|c| * ‖M‖ ^ 2) * q := by
        have hb := crossBound b x y
        change -b * (⟪x, y⟫_ℝ + ⟪x, y⟫_ℝ) ≤ |b| * q at hb
        linarith only [hbase, ha, hb, hc]
      _ = scale * q := by dsimp only [scale]; ring
  calc
    (K / scale) * modifiedInner A C M a b c h h ≤ (K / scale) * (scale * q) :=
      mul_le_mul_of_nonneg_left hupper (div_pos hK hscale).le
    _ = K * q := by rw [← mul_assoc, div_mul_cancel₀ _ hscale.ne']
    _ ≤ modifiedInner A C M a b c h (L h) := estimate h hh
