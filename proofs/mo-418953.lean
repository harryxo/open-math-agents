import OMAStatements.S_mo_418953
import Mathlib

open OMA.S_mo_418953

namespace OMA.P_mo_418953

-- Lexicographic indices of the cube points, with the third coordinate varying fastest.
private def numbering : Cube 2 ≃ Fin 125 :=
  (Equiv.prodCongr (Equiv.refl (Fin 5)) finProdFinEquiv).trans finProdFinEquiv

-- A perfect matching between two copies of the cube, and its inverse.
private def forwardTable : List (Fin 125) :=
  [6, 27, 32, 9, 28, 35, 30, 11, 4, 13, 36, 37, 16, 17, 34,
   21, 20, 47, 24, 39, 46, 45, 48, 49, 44, 1, 2, 3, 54, 33,
   0, 7, 12, 53, 8, 5, 60, 43, 14, 19, 10, 15, 22, 69, 18,
   65, 66, 23, 74, 73, 76, 25, 26, 79, 84, 31, 50, 77, 38, 29,
   40, 81, 58, 83, 94, 95, 70, 41, 72, 93, 96, 91, 42, 99, 98,
   105, 52, 51, 104, 103, 100, 55, 112, 59, 78, 61, 56, 57, 64, 119,
   120, 67, 62, 63, 68, 71, 90, 117, 124, 123, 106, 75, 82, 109, 108,
   101, 102, 111, 114, 89, 80, 87, 86, 107, 88, 85, 110, 121, 122, 113,
   116, 115, 92, 97, 118]

private def inverseTable : List (Fin 125) :=
  [30, 25, 26, 27, 8, 35, 0, 31, 34, 3, 40, 7, 32, 9, 38,
   41, 12, 13, 44, 39, 16, 15, 42, 47, 18, 51, 52, 1, 4, 59,
   6, 55, 2, 29, 14, 5, 10, 11, 58, 19, 60, 67, 72, 37, 24,
   21, 20, 17, 22, 23, 56, 77, 76, 33, 28, 81, 86, 87, 62, 83,
   36, 85, 92, 93, 88, 45, 46, 91, 94, 43, 66, 95, 68, 49, 48,
   101, 50, 57, 84, 53, 110, 61, 102, 63, 54, 115, 112, 111, 114, 109,
   96, 71, 122, 69, 64, 65, 70, 123, 74, 73, 80, 105, 106, 79, 78,
   75, 100, 113, 104, 103, 116, 107, 82, 119, 108, 121, 120, 97, 124, 89,
   90, 117, 118, 99, 98]

private def next (i : Fin 125) : Fin 125 := (forwardTable[i.val]?).getD 0

private def previous (i : Fin 125) : Fin 125 := (inverseTable[i.val]?).getD 0

private theorem left_inverse : Function.LeftInverse previous next := by
  change ∀ i : Fin 125, previous (next i) = i
  decide

private theorem right_inverse : Function.RightInverse previous next := by
  change ∀ i : Fin 125, next (previous i) = i
  decide

private def indexPerm : Equiv.Perm (Fin 125) where
  toFun := next
  invFun := previous
  left_inv := left_inverse
  right_inv := right_inverse

private def permutation : Equiv.Perm (Cube 2) :=
  numbering.trans (indexPerm.trans numbering.symm)

set_option maxRecDepth 4096 in
private theorem displacement : ∀ i : Cube 2, squaredDistance i (permutation i) = 2 := by
  decide

end OMA.P_mo_418953

open OMA.P_mo_418953

theorem OMA.solution : type_of% @OMA.S_mo_418953.main := by
  refine ⟨2, 2, by decide, by decide, permutation.permMatrix ℂ, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp
  · intro i j hij
    have hne : permutation i ≠ j := fun h => hij (h ▸ displacement i)
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, hne]
