import OMAStatements.S_mo_260424
import Mathlib

open Matrix
open scoped Matrix ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_260424.main := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![15, 20; 0, 0]
  let C : Matrix (Fin 2) (Fin 2) ℂ := !![3, 4; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![9, 12; 12, 16]
  have hB : Cᴴ * C = B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [C, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]
  refine ⟨A, B, hB ▸ Matrix.posSemidef_conjTranspose_mul_self C, ?_, 0, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]
  · norm_num [A, B]
