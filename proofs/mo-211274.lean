import OMAStatements.S_mo_211274
import Mathlib

open scoped ComplexOrder
open Matrix OMA.S_mo_211274

namespace OMA.P_mo_211274

private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ

-- The scalar correction vanishes on every matrix unit.
private noncomputable def correction (A : M₂) : M₂ :=
  Matrix.diagonal (fun _ => (↑(((A 0 0).re * (A 1 1).re) ^ 2) : ℂ))

private noncomputable def exampleMap (A : M₂) : M₂ :=
  Aᵀ + correction A

private theorem correction_nonneg (A : M₂) : (correction A).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  exact Complex.zero_le_real.mpr (sq_nonneg _)

private def bellVector (p : Fin 2 × Fin 2) : ℂ :=
  if p.1 = p.2 then 1 else 0

private noncomputable def bellMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec bellVector (star bellVector)

private def embedding : Fin 2 → Fin 2 × Fin 2 :=
  ![(0, 1), (1, 0)]

private theorem not_two_positive : ¬ (amplify exampleMap bellMatrix).PosSemidef := by
  intro h
  have htest := (h.submatrix embedding).dotProduct_mulVec_nonneg (![1, -1] : Fin 2 → ℂ)
  norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix, embedding,
    amplify, exampleMap, correction, Matrix.add_apply, Matrix.transpose, Matrix.of_apply,
    Matrix.diagonal_apply, bellMatrix, Matrix.vecMulVec_apply, bellVector,
    Complex.nonneg_iff] at htest

private theorem not_linear :
    ¬ ∃ L : M₂ →ₗ[ℂ] M₂, ∀ A, L A = exampleMap A := by
  rintro ⟨L, hL⟩
  have h := map_add L (1 : M₂) (1 : M₂)
  simp only [hL] at h
  have hentry := congrArg (fun A : M₂ => (A 0 0).re) h
  norm_num [exampleMap, correction, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Matrix.ofNat_apply] at hentry

private theorem nonscalar : ∃ A : M₂, ∀ c : ℂ, exampleMap A ≠ c • 1 := by
  refine ⟨!![0, 1; 0, 0], fun c h => ?_⟩
  have hentry := congrArg (fun A : M₂ => (A 1 0).re) h
  norm_num [exampleMap, correction, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply] at hentry

end OMA.P_mo_211274

open OMA.P_mo_211274

theorem OMA.solution : type_of% @OMA.S_mo_211274.main := by
  refine ⟨2, 2, exampleMap, ?_, ?_, ?_, not_linear, nonscalar⟩
  · intro A hA
    exact hA.transpose.add (correction_nonneg A)
  · intro A hA
    exact hA.transpose.add (correction_nonneg A).isHermitian
  · intro h
    exact not_two_positive (h 2 bellMatrix (Matrix.posSemidef_vecMulVec_self_star bellVector))
