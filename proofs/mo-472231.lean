import OMAStatements.S_mo_472231
import Mathlib

namespace OMA.P_mo_472231

open OMA.S_mo_472231

lemma sq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The two pieces: `(1, 1, 0, 0)` and `(0, 0, 1, -1)`. -/
noncomputable def w : Fin 2 → Fin (2 ^ (2 * 1)) → ℝ :=
  ![fun t => if (t : ℕ) = 0 ∨ (t : ℕ) = 1 then 1 else 0,
    fun t => if (t : ℕ) = 2 then 1 else if (t : ℕ) = 3 then -1 else 0]

lemma hpow2 (s t : ℕ) : hpow 2 s t =
    h (s / 2) (t / 2) * h (s % 2 / 1) (t % 2 / 1) := by
  simp [hpow]

lemma hmul_eq (v : Fin (2 ^ (2 * 1)) → ℝ) (s : Fin (2 ^ (2 * 1))) :
    hmul (2 * 1) v s = ∑ t : Fin 4, hpow 2 s t * v t := rfl

lemma key : IsPartition 1 2 w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j h0
    fin_cases j
    · have := congrFun h0 0
      simp [w] at this
    · have := congrFun h0 2
      simp [w] at this
  · intro j s
    fin_cases j <;> fin_cases s <;> simp [w]
  · intro j s
    rw [hmul_eq]
    fin_cases j <;> fin_cases s <;>
      simp [Fin.sum_univ_four, hpow2, h, w, sq2] <;> norm_num [sq2]
  · simp [Fin.sum_univ_two, Fin.sum_univ_four, w]
    norm_num
  · refine ⟨?_, ?_⟩
    · intro s
      fin_cases s <;> simp [w]
    · intro s
      rw [hmul_eq]
      fin_cases s <;>
        simp [Fin.sum_univ_four, Fin.sum_univ_two, hpow2, h, w, sq2] <;> norm_num [sq2]

end OMA.P_mo_472231

theorem OMA.solution : type_of% @OMA.S_mo_472231.main := by
  exact ⟨1, 2, OMA.P_mo_472231.w, by norm_num, OMA.P_mo_472231.key⟩
