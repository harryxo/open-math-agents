import OMAStatements.S_mo_20351
import Mathlib

open OMA.S_mo_20351

theorem OMA.solution : type_of% @OMA.S_mo_20351.main := by
  intro 𝕜 E _ _ _ _ π hπ
  obtain ⟨x, hx⟩ := hπ (ContinuousMap.const (DualBall 𝕜 E) (1 : 𝕜))
  obtain ⟨g, hg, hgval⟩ := exists_dual_vector'' 𝕜 (-x)
  have hgx : g x = -(‖x‖ : 𝕜) := by
    rw [map_neg, norm_neg] at hgval
    exact neg_eq_iff_eq_neg.mp hgval
  let p : DualBall 𝕜 E :=
    ⟨g.toWeakDual, mem_closedBall_zero_iff.mpr (by simpa only
      [StrongDual.toStrongDual_toWeakDual] using hg)⟩
  have hpoint : ((π - evaluation 𝕜 E) x) p = (1 : 𝕜) - g x := by
    change π x p - g x = 1 - g x
    simp only [hx, ContinuousMap.const_apply]
  have hnorm : ‖(1 : 𝕜) - g x‖ = 1 + ‖x‖ := by
    rw [hgx, sub_neg_eq_add, ← RCLike.ofReal_one, ← RCLike.ofReal_add, RCLike.norm_ofReal]
    exact abs_of_nonneg (by positivity)
  have hbound : 1 + ‖x‖ ≤ ‖π - evaluation 𝕜 E‖ * ‖x‖ := by
    rw [← hnorm, ← hpoint]
    exact (ContinuousMap.norm_coe_le_norm ((π - evaluation 𝕜 E) x) p).trans
      ((π - evaluation 𝕜 E).le_opNorm x)
  by_contra! hle
  have hupper := mul_le_mul_of_nonneg_right hle (norm_nonneg x)
  linarith
