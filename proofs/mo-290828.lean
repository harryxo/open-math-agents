import OMAStatements.S_mo_290828
import Mathlib

open scoped Pointwise Matrix
open OMA.S_mo_290828

namespace OMA.P_mo_290828

private theorem sample_hermitian (n : ℕ) (s : Upper n → Bool) :
    (sampleMatrix n s).IsHermitian := by
  change (sampleMatrix n s)ᴴ = sampleMatrix n s
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [sampleMatrix, hij, not_lt_of_gt hij]
  · rfl
  · simp [sampleMatrix, hji, not_lt_of_gt hji]

private theorem largest_smul {n : ℕ} [Nonempty (Fin n)] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    sSup (spectrum ℝ (t • A)) = t * sSup (spectrum ℝ A) := by
  have hgreatest : IsGreatest (spectrum ℝ A) (sSup (spectrum ℝ A)) := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).isCompact.isGreatest_sSup (Set.range_nonempty _)
  rw [spectrum.smul_eq_smul t A ⟨_, hgreatest.1⟩]
  apply IsGreatest.csSup_eq
  refine ⟨Set.smul_mem_smul_set hgreatest.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact mul_le_mul_of_nonneg_left (hgreatest.2 hx) ht

end OMA.P_mo_290828

open OMA.P_mo_290828

theorem OMA.solution : type_of% @OMA.S_mo_290828.main := by
  intro n _ hn μ _ _
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply congrArg (fun f : (Upper n → Bool) → ℝ => μ.map f)
  funext s
  simp only [largestEigenvalue]
  have ht : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by positivity
  rw [largest_smul (sample_hermitian n s) ht, div_eq_mul_inv, mul_comm]
