import OMAStatements.S_mo_109569
import Mathlib

open Matrix Polynomial

namespace OMA.P_mo_109569

open OMA.S_mo_109569

private theorem det_degree_le {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℂ))
    (hM : ∀ i j, (M i j).natDegree ≤ 1) : M.det.natDegree ≤ n := by
  classical
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  calc
    (Equiv.Perm.sign σ • ∏ i, M (σ i) i).natDegree
        ≤ (∏ i, M (σ i) i).natDegree := natDegree_smul_le _ _
    _ ≤ ∑ i, (M (σ i) i).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => hM (σ i) i
    _ = n := by simp

private theorem eval_constant_vector {n : ℕ} (z : ℂ) (v : Fin n → ℂ) :
    evalRingHom z ∘ (C ∘ v) = v := by
  funext i
  simp

private theorem matrix_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℝ) :
    (evalRingHom (k : ℂ)).mapMatrix (-A).charmatrix = shifted A k := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [RingHom.mapMatrix_apply, shifted, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      add_comm]
  · simp [RingHom.mapMatrix_apply, shifted, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_eq_mul, hij]

end OMA.P_mo_109569

open OMA.S_mo_109569 OMA.P_mo_109569

theorem OMA.solution : type_of% @OMA.S_mo_109569.main := by
  intro n A x hinv _ _
  let M := (-A).charmatrix
  let b := A *ᵥ x
  have hM (i j : Fin n) : (M i j).natDegree ≤ 1 := by
    by_cases hij : i = j
    · subst j
      change ((-A).charmatrix i i).natDegree ≤ 1
      rw [Matrix.charmatrix_apply_eq, natDegree_X_sub_C]
    · simp [M, hij]
  refine ⟨(C ∘ x) ⬝ᵥ M.cramer (C ∘ b), M.det, ?_, det_degree_le M hM, ?_⟩
  · unfold dotProduct
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [Matrix.cramer_apply]
    apply det_degree_le
    intro j l
    rw [Matrix.updateCol_apply]
    split
    · simp
    · exact hM j l
  · intro k hk
    let E := evalRingHom (k : ℂ)
    have heval : E.mapMatrix M = shifted A k := matrix_eval A k
    have hden : E M.det = (shifted A k).det := by
      rw [RingHom.map_det, heval]
    have hcramer : E ∘ M.cramer (C ∘ b) = (shifted A k).cramer b := by
      funext i
      simp only [Function.comp_apply, Matrix.cramer_apply, RingHom.map_det,
        RingHom.mapMatrix_apply, Matrix.map_updateCol]
      rw [← RingHom.mapMatrix_apply, heval, eval_constant_vector]
    have hnum : E ((C ∘ x) ⬝ᵥ M.cramer (C ∘ b)) = x ⬝ᵥ (shifted A k).cramer b := by
      rw [RingHom.map_dotProduct, eval_constant_vector, hcramer]
    change E M.det ≠ 0 ∧ value A x k = E ((C ∘ x) ⬝ᵥ M.cramer (C ∘ b)) / E M.det
    rw [hden, hnum]
    refine ⟨hinv k hk, ?_⟩
    have hu : IsUnit (shifted A k).det := isUnit_iff_ne_zero.mpr (hinv k hk)
    rw [← Matrix.det_smul_inv_mulVec_eq_cramer _ _ hu, dotProduct_smul,
      smul_eq_mul, eq_div_iff (hinv k hk)]
    exact mul_comm _ _
