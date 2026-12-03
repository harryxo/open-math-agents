import OMAStatements.S_mo_272552
import Mathlib

namespace OMA.P_mo_272552

open OMA.S_mo_272552 Matrix
open scoped Matrix

private noncomputable def M : Mat 3 := !![7, 1, 3; 1, 5, 5; 3, 5, 7]
private noncomputable def x : Fin 3 → ℝ := ![1, 0, 0]
private noncomputable def L : Mat 3 :=
  !![1/2, 1/4, 1/4; 1/4, 1/2, 1/4; 1/4, 1/4, 1/2]
private noncomputable def K : Mat 3 := !![1, 0, 0; 0, 3/4, 1/4; 0, 1/4, 3/4]
private noncomputable def H : Mat 3 := !![3/4, 1/8, 1/8; 1/8, 5/8, 1/4; 1/8, 1/4, 5/8]

private theorem M_pos : M.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M, conjTranspose]
  · intro v hv
    have he : star v ⬝ᵥ (M *ᵥ v) =
        5 * (v 1 + v 2 + v 0 / 5)^2 + 2 * (v 2 + v 0)^2 + (24/5) * (v 0)^2 := by
      simp [M, dotProduct, mulVec, Fin.sum_univ_three]
      ring
    rw [he]
    by_cases h0 : v 0 = 0
    · by_cases h2 : v 2 = 0
      · have h1 : v 1 ≠ 0 := by
          intro h
          apply hv
          ext i
          fin_cases i <;> assumption
        simp [h0, h2]
        positivity
      · simp [h0]
        exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

private theorem pos_L : L.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L, conjTranspose]
  · intro v hv
    have he : star v ⬝ᵥ (L *ᵥ v) =
        ((v 0)^2 + (v 1)^2 + (v 2)^2 + (v 0 + v 1 + v 2)^2) / 4 := by
      simp [L, dotProduct, mulVec, Fin.sum_univ_three]
      ring
    rw [he]
    rcases (Function.ne_iff.mp hv) with ⟨i, hi⟩
    fin_cases i <;> simp at hi <;> positivity

private theorem pos_K : K.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [K, conjTranspose]
  · intro v hv
    have he : star v ⬝ᵥ (K *ᵥ v) =
        (4 * (v 0)^2 + 2 * (v 1)^2 + 2 * (v 2)^2 + (v 1 + v 2)^2) / 4 := by
      simp [K, dotProduct, mulVec, Fin.sum_univ_three]
      ring
    rw [he]
    rcases (Function.ne_iff.mp hv) with ⟨i, hi⟩
    fin_cases i <;> simp at hi <;> positivity

private theorem feasible_L (b : Bool) : L ∈ feasible M x b := by
  refine ⟨?_, ?_, ?_, fun _ => pos_L, ![6, 0, 6], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [L, cons_val_two, vecHead, vecTail]
  · intro j
    fin_cases j <;> norm_num [L, Fin.sum_univ_three, cons_val_two, vecHead, vecTail]
  · rw [isUnit_iff_ne_zero, det_fin_three]
    norm_num [L, cons_val_two, vecHead, vecTail]
  · intro i
    fin_cases i <;> norm_num
  · ext i
    fin_cases i <;> norm_num [L, M, x, mulVec, dotProduct, Fin.sum_univ_three, cons_val_two, vecHead, vecTail]

private theorem feasible_K (b : Bool) : K ∈ feasible M x b := by
  refine ⟨?_, ?_, ?_, fun _ => pos_K, ![7, 0, 4], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [K, cons_val_two, vecHead, vecTail]
  · intro j
    fin_cases j <;> norm_num [K, Fin.sum_univ_three, cons_val_two, vecHead, vecTail]
  · rw [isUnit_iff_ne_zero, det_fin_three]
    norm_num [K, cons_val_two, vecHead, vecTail]
  · intro i
    fin_cases i <;> norm_num
  · ext i
    fin_cases i <;> norm_num [K, M, x, mulVec, dotProduct, Fin.sum_univ_three, cons_val_two, vecHead, vecTail]

private theorem not_feasible_H (b : Bool) : H ∉ feasible M x b := by
  rintro ⟨_, _, _, _, y, hy, he⟩
  have h0 := congrFun he (0 : Fin 3)
  have h1 := congrFun he (1 : Fin 3)
  have h2 := congrFun he (2 : Fin 3)
  norm_num [H, M, x, mulVec, dotProduct, Fin.sum_univ_three, cons_val_two, vecHead, vecTail] at h0 h1 h2
  linarith [hy 1]

theorem result :
    ∃ (n : ℕ) (M : Mat n) (x : Fin n → ℝ),
      (∀ i j, 0 < M i j) ∧ M.PosDef ∧ (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
      ∀ (spd : Bool) (E : Type) [AddCommGroup E] [Module ℝ E]
        (C : Set E) (f : E →ᵃ[ℝ] Mat n),
        Convex ℝ C → f '' C ≠ feasible M x spd := by
  refine ⟨3, M, x, ?_, M_pos, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [M]
  · intro i
    fin_cases i <;> norm_num [x]
  · norm_num [x, Fin.sum_univ_three, cons_val_two, vecHead, vecTail]
  · intro b E _ _ C f hC he
    have hc : Convex ℝ (feasible M x b) := he ▸ hC.affine_image f
    have hh : (1/2 : ℝ) • L + (1/2 : ℝ) • K ∈ feasible M x b :=
      hc (feasible_L b) (feasible_K b) (by norm_num) (by norm_num) (by norm_num)
    have hm : (1/2 : ℝ) • L + (1/2 : ℝ) • K = H := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [L, K, H]
    exact not_feasible_H b (hm ▸ hh)

end OMA.P_mo_272552

theorem OMA.solution : type_of% @OMA.S_mo_272552.main := by
  exact OMA.P_mo_272552.result
