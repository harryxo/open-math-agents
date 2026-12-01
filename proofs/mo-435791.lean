import OMAStatements.S_mo_435791
import Mathlib

open scoped Matrix

namespace OMA.P_mo_435791

open OMA.S_mo_435791

private theorem conj_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    entryConj n A i j = star (A i j) := rfl

private theorem conj_involutive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    entryConj n (entryConj n A) = A := by
  ext i j
  simp only [conj_apply, star_star]

private theorem candidate_exists (n : ℕ) (z : Matrix (Fin n) (Fin n) ℂ)
    (hz : z * entryConj n z = 1) :
    ∃ s : Finset (Fin n), (rowCandidate z s).det ≠ 0 ∧
      entryConj n (rowCandidate z s) = rowCandidate z s * z := by
  classical
  let A := 1 + entryConj n z
  let B := 1 - entryConj n z
  have hreverse : entryConj n z * z = 1 := by
    simpa only [map_mul, conj_involutive, map_one] using congrArg (entryConj n) hz
  have hsum : A + B = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    dsimp only [A, B]
    rw [two_smul]
    abel
  have hnonzero : (A + B).det ≠ 0 := by
    rw [hsum, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by norm_num)
  have hs : ∃ s : Finset (Fin n), (Matrix.of (s.piecewise A B)).det ≠ 0 := by
    by_contra! h
    apply hnonzero
    have hexpand : (A + B).det = ∑ s : Finset (Fin n), (Matrix.of (s.piecewise A B)).det :=
      (Matrix.detRowAlternating (n := Fin n) (R := ℂ)).toMultilinearMap.map_add_univ A B
    rw [hexpand]
    exact Finset.sum_eq_zero fun s _ => h s
  obtain ⟨s, hs⟩ := hs
  let d (i : Fin n) : ℂ := if i ∈ s then 1 else Complex.I
  have hscale : rowCandidate z s = Matrix.diagonal d * Matrix.of (s.piecewise A B) := by
    ext i j
    by_cases hi : i ∈ s <;> simp [rowCandidate, Matrix.diagonal_mul, d, Finset.piecewise, A, B, hi]
  have hd : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      by_cases hi : i ∈ s <;> simp [d, hi, Complex.I_ne_zero]
  refine ⟨s, ?_, ?_⟩
  · rw [hscale, Matrix.det_mul]
    exact mul_ne_zero hd hs
  have hA : entryConj n A = A * z := by
    simp only [A, map_add, map_one, conj_involutive, add_mul, one_mul, hreverse]
    exact add_comm _ _
  have hSmul : entryConj n (Complex.I • B) = (-Complex.I) • entryConj n B := by
    ext i j
    change (starRingEnd ℂ) (Complex.I * B i j) = (-Complex.I) * (starRingEnd ℂ) (B i j)
    rw [map_mul, Complex.conj_I]
  have hB : entryConj n (Complex.I • B) = (Complex.I • B) * z := by
    rw [hSmul, smul_mul_assoc]
    simp only [B, map_sub, map_one, conj_involutive, sub_mul, one_mul, hreverse]
    rw [neg_smul, smul_sub, smul_sub, neg_sub]
  have hrow (i j : Fin n) :
      rowCandidate z s i j = if i ∈ s then A i j else (Complex.I • B) i j := rfl
  ext i j
  by_cases hi : i ∈ s
  · simpa only [Matrix.mul_apply, conj_apply, hrow, if_pos hi] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hA
  · simpa only [Matrix.mul_apply, conj_apply, hrow, if_neg hi] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hB

theorem answer :
    (∀ (n : ℕ) (z : Matrix (Fin n) (Fin n) ℂ), z * entryConj n z = 1 →
      ∃ s : Finset (Fin n), (rowCandidate z s).det ≠ 0 ∧
        entryConj n (rowCandidate z s) = rowCandidate z s * z) ∧
    rowCandidate (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) {0} =
      !![1, 1; -Complex.I, Complex.I] := by
  refine ⟨candidate_exists, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rowCandidate, entryConj, Matrix.one_apply]

end OMA.P_mo_435791

theorem OMA.solution : type_of% @OMA.S_mo_435791.main := by
  exact OMA.P_mo_435791.answer
