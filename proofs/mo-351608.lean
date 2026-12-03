import OMAStatements.S_mo_351608
import Mathlib

open OMA.S_mo_351608 in
theorem OMA.solution : type_of% @OMA.S_mo_351608.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have entry := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 0).im) h
    norm_num [X, Y, Matrix.mul_apply, Fin.sum_univ_succ] at entry
  · intro h
    have entry := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 1).re) h
    norm_num [X, Z, Matrix.mul_apply, Fin.sum_univ_succ] at entry
  · intro h
    have entry := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 1).im) h
    norm_num [Y, Z, Matrix.mul_apply, Fin.sum_univ_succ] at entry
