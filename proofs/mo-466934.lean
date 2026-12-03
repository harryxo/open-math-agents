import OMAStatements.S_mo_466934
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466934.main := by
  intro s r
  have hs := Real.sin_sq_add_cos_sq s
  refine ⟨?_, ?_, ?_, by ring, ?_, ?_, ?_, ?_, Real.hasDerivAt_sin r⟩
  · calc
      (Real.cos r * Real.cos s)^2 + (Real.cos r * Real.sin s)^2 + (Real.sin r)^2 =
          (Real.cos r)^2 * ((Real.sin s)^2 + (Real.cos s)^2) + (Real.sin r)^2 := by ring
      _ = 1 := by rw [hs, mul_one, Real.cos_sq_add_sin_sq]
  · calc
      (-Real.cos r * Real.sin s)^2 + (Real.cos r * Real.cos s)^2 =
          (Real.cos r)^2 * ((Real.sin s)^2 + (Real.cos s)^2) := by ring
      _ = (Real.cos r)^2 := by rw [hs, mul_one]
  · calc
      (-Real.sin r * Real.cos s)^2 + (-Real.sin r * Real.sin s)^2 + (Real.cos r)^2 =
          (Real.sin r)^2 * ((Real.sin s)^2 + (Real.cos s)^2) + (Real.cos r)^2 := by ring
      _ = 1 := by rw [hs, mul_one, Real.sin_sq_add_cos_sq]
  · simpa only [mul_neg, neg_mul] using (Real.hasDerivAt_cos s).const_mul (Real.cos r)
  · exact (Real.hasDerivAt_sin s).const_mul (Real.cos r)
  · exact (Real.hasDerivAt_cos r).mul_const (Real.cos s)
  · exact (Real.hasDerivAt_cos r).mul_const (Real.sin s)
