import OMAStatements.S_mo_137659
import Mathlib

namespace OMA.P_mo_137659

theorem sq_eq_one_iff' (x : ℝ) : x ^ 2 - 1 = 0 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have h' : (x - 1) * (x + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> subst h <;> norm_num

end OMA.P_mo_137659

theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext ⟨x, y⟩
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have hx : (x ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have hy : (y ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have hx' := (OMA.P_mo_137659.sq_eq_one_iff' x).mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx)
    have hy' := (OMA.P_mo_137659.sq_eq_one_iff' y).mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy)
    rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy' <;> simp [hx', hy']
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
