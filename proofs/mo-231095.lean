import OMAStatements.S_mo_231095
import Mathlib

/-- The absolute determinant is multiplicative, and its real powers are
positive on nonsingular matrices. For 1 + n * c ≠ 0, the same determinant
calculation gives inverse exponent -c / (1 + n * c). -/
theorem OMA.solution : type_of% @OMA.S_mo_231095.main := by
  intro n A B c hA _hB
  constructor
  · rw [Matrix.det_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos (abs_pos.mpr hA) c).ne') hA
