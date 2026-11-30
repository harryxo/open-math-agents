import OMAStatements.S_mo_370483
import Mathlib

namespace OMA.P_mo_370483

private def diagonalMap : ℤ × ℤ →+* Matrix (Fin 2) (Fin 2) ℤ :=
  (Matrix.diagonalRingHom (Fin 2) ℤ).comp
    (RingHom.pi fun i : Fin 2 =>
      if i = 0 then RingHom.fst ℤ ℤ else RingHom.snd ℤ ℤ)

private def matrixUnit : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.single 0 1 1

private theorem diagonalMap_entry :
    (diagonalMap (1, 0) * matrixUnit : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ≠
      (matrixUnit * diagonalMap (1, 0) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by
  decide

end OMA.P_mo_370483

theorem OMA.solution : type_of% @OMA.S_mo_370483.main := by
  let R := Matrix (Fin 2) (Fin 2) ℤ
  let f := OMA.P_mo_370483.diagonalMap
  refine ⟨RingCat.of R, f, ?_⟩
  rintro ⟨B, C, e, he⟩
  let x : R := OMA.P_mo_370483.matrixUnit
  have hcomm : f (1, 0) * x = x * f (1, 0) := by
    apply e.injective
    have hunit : e (f (1, 0)) = ((1 : B), (0 : C)) := by
      simpa using he (1, 0)
    rw [map_mul, map_mul, hunit]
    rcases e x with ⟨b, c⟩
    simp
  exact OMA.P_mo_370483.diagonalMap_entry (congrArg (fun M : R => M 0 1) hcomm)
