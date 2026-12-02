import OMAStatements.S_mo_302401
import Mathlib

namespace OMA.P_mo_302401

open OMA.S_mo_302401

theorem payoffDifference (s c y : ℝ) (h : c ≤ y) :
    betValue s c y - checkValue y = y - (1 + s) * c := by
  rw [betValue, checkValue, max_eq_left (sub_nonpos.mpr h), min_eq_left h]
  ring

end OMA.P_mo_302401

open OMA.S_mo_302401 OMA.P_mo_302401

theorem OMA.solution : type_of% @OMA.S_mo_302401.main := by
  intro x _ hx
  have cutoffProduct (s : ℝ) (hs : 0 < s) :
      x s = x 0 / (1 + s) ↔ (1 + s) * x s = x 0 := by
    have hn : 1 + s ≠ 0 := by linarith
    rw [eq_div_iff hn, mul_comm (x s) (1 + s)]
  have indifferent (s : ℝ) (hs : 0 < s) :
      betValue s (x s) (x 0) = checkValue (x 0) ↔ x s = x 0 / (1 + s) := by
    calc
      _ ↔ betValue s (x s) (x 0) - checkValue (x 0) = 0 := sub_eq_zero.symm
      _ ↔ x 0 - (1 + s) * x s = 0 := by
        rw [payoffDifference s (x s) (x 0) (hx s hs).2]
      _ ↔ _ := by rw [sub_eq_zero, cutoffProduct s hs, eq_comm]
  refine ⟨⟨fun h s hs => (indifferent s hs).mp (h s hs),
    fun h s hs => (indifferent s hs).mpr (h s hs)⟩, ?_⟩
  intro h y hy s hs
  rw [payoffDifference s (x s) y ((hx s hs).2.trans hy.1),
    (cutoffProduct s hs).mp (h s hs)]
