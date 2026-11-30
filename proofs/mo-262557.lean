import OMAStatements.S_mo_262557
import Mathlib

/-!
A solution not in the list: it comes from the Klein bottle group `⟨x, y | x y x⁻¹ = y⁻¹⟩`
factorized as `⟨x⟩ ⬝ ⟨y x²⟩`, where neither factor is normal. Writing `b^n a^m = a^(α^n m) b^(β^m n)`
with `a = x`, `b = y x²` gives `α m = m` for even `m`, `α m = m + 4` for odd `m`, and `β n = -n`.
-/

namespace OMA.P_mo_262557

/-- `α m = m` for even `m`, `α m = m + 4` for odd `m`. -/
def alpha : Equiv.Perm ℤ where
  toFun k := if k % 2 = 0 then k else k + 4
  invFun k := if k % 2 = 0 then k else k - 4
  left_inv k := by
    by_cases h : k % 2 = 0
    · simp [h]
    · have h2 : ¬ (k + 4) % 2 = 0 := by omega
      simp [h, h2]
  right_inv k := by
    by_cases h : k % 2 = 0
    · simp [h]
    · have h2 : ¬ (k - 4) % 2 = 0 := by omega
      simp [h, h2]

theorem alpha_apply (k : ℤ) : alpha k = if k % 2 = 0 then k else k + 4 := rfl

theorem alpha_inv_apply (k : ℤ) : alpha⁻¹ k = if k % 2 = 0 then k else k - 4 := rfl

theorem alpha_zpow (n : ℤ) : ∀ k : ℤ, (alpha ^ n) k = if k % 2 = 0 then k else k + 4 * n := by
  induction n using Int.induction_on with
  | zero => intro k; split_ifs <;> simp
  | succ i ih =>
    intro k
    rw [zpow_add_one, Equiv.Perm.mul_apply, alpha_apply]
    by_cases h : k % 2 = 0
    · rw [if_pos h, ih, if_pos h, if_pos h]
    · have h2 : ¬ (k + 4) % 2 = 0 := by omega
      rw [if_neg h, ih, if_neg h2, if_neg h]
      ring
  | pred i ih =>
    intro k
    rw [zpow_sub_one, Equiv.Perm.mul_apply, alpha_inv_apply]
    by_cases h : k % 2 = 0
    · rw [if_pos h, ih, if_pos h, if_pos h]
    · have h2 : ¬ (k - 4) % 2 = 0 := by omega
      rw [if_neg h, ih, if_neg h2, if_neg h]
      ring

theorem beta_zpow (m : ℤ) : ∀ n : ℤ, (Equiv.neg ℤ ^ m) n = if m % 2 = 0 then n else -n := by
  induction m using Int.induction_on with
  | zero => intro n; simp
  | succ i ih =>
    intro n
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    by_cases h : (i : ℤ) % 2 = 0
    · have h2 : ¬ ((i : ℤ) + 1) % 2 = 0 := by omega
      rw [if_pos h, if_neg h2]
      rfl
    · have h2 : ((i : ℤ) + 1) % 2 = 0 := by omega
      rw [if_neg h, if_pos h2]
      show - -n = n
      ring
  | pred i ih =>
    intro n
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    by_cases h : -(i : ℤ) % 2 = 0
    · have h2 : ¬ (-(i : ℤ) - 1) % 2 = 0 := by omega
      rw [if_pos h, if_neg h2]
      rfl
    · have h2 : (-(i : ℤ) - 1) % 2 = 0 := by omega
      rw [if_neg h, if_pos h2]
      show - -n = n
      ring

end OMA.P_mo_262557

open OMA.P_mo_262557 in
theorem OMA.solution : type_of% @OMA.S_mo_262557.main := by
  refine ⟨alpha, Equiv.neg ℤ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rfl
  · rfl
  · intro n m m'
    rw [alpha_zpow, alpha_zpow, alpha_zpow, beta_zpow]
    split_ifs <;> omega
  · intro m n n'
    rw [beta_zpow, beta_zpow, beta_zpow, alpha_zpow]
    split_ifs <;> omega
  · intro h
    have h1 : alpha 1 = 5 := rfl
    rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
    · have := congrFun ha 1
      rw [h1] at this
      exact absurd this (by norm_num)
    · have := congrFun ha 1
      rw [h1] at this
      exact absurd this (by norm_num)
    · have := congrFun ha 1
      rw [h1] at this
      exact absurd this (by norm_num)
    · have := congrFun ha 1
      rw [h1] at this
      exact absurd this (by norm_num)
