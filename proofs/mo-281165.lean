import OMAStatements.S_mo_281165
import Mathlib

namespace OMA.P_mo_281165

open Matrix OMA.S_mo_281165
open scoped RealInnerProductSpace

private theorem leastGain_le_eigenvalue {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosSemidef) (i : Fin d) : leastGain B ≤ hB.1.eigenvalues i := by
  let e := hB.1.eigenvectorBasis i
  have he : ‖e‖ = 1 := hB.1.eigenvectorBasis.norm_eq_one i
  have hev : B.toEuclideanLin e = hB.1.eigenvalues i • e := by
    apply WithLp.ofLp_injective
    exact hB.1.mulVec_eigenvectorBasis i
  have hg : ‖B.toEuclideanLin e‖ = hB.1.eigenvalues i := by
    rw [hev, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (hB.eigenvalues_nonneg i)]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨x, _, rfl⟩
    exact norm_nonneg _
  · exact ⟨e, he, hg.symm⟩

private theorem diagonal_block_bound {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosSemidef) (x : EuclideanSpace ℝ (Fin d)) :
    leastGain B * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) := by
  let gain := leastGain B
  have hDiag : (diagonal hB.1.eigenvalues - gain • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
    have hEq : diagonal (fun i => hB.1.eigenvalues i - gain) =
        diagonal hB.1.eigenvalues - gain • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [Matrix.sub_apply, Matrix.smul_apply]
      · simp [Matrix.sub_apply, Matrix.smul_apply, hij]
    rw [← hEq, posSemidef_diagonal_iff]
    intro i
    simpa using sub_nonneg.mpr (leastGain_le_eigenvalue hB i)
  let U := hB.1.eigenvectorUnitary
  have hSpec : B = Unitary.conjStarAlgAut ℝ _ U (diagonal hB.1.eigenvalues) := by
    simpa only [U, RCLike.ofReal_real_eq_id, Function.id_comp] using hB.1.spectral_theorem
  have hConj :
      (Unitary.conjStarAlgAut ℝ _ U (diagonal hB.1.eigenvalues - gain • 1)).PosSemidef := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hDiag.mul_mul_conjTranspose_same (U : Matrix (Fin d) (Fin d) ℝ)
  have hShift : (B - gain • 1).PosSemidef := by
    rwa [map_sub, map_smul, map_one, ← hSpec] at hConj
  have hNorm : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, pow_two]
  have hQ := hShift.dotProduct_mulVec_nonneg x.ofLp
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hNorm] at hQ
  exact sub_nonneg.mp hQ

private theorem off_diagonal_block_bound {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    -(‖x‖ * ‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖) ≤
      x.ofLp ⬝ᵥ (B *ᵥ y.ofLp) := by
  let L := B.toEuclideanLin.toContinuousLinearMap
  have hInner : ⟪x, L y⟫ = x.ofLp ⬝ᵥ (B *ᵥ y.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change x.ofLp ⬝ᵥ (B.toEuclideanLin y).ofLp = _
    rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  rw [← hInner]
  apply neg_le_of_abs_le
  calc
    _ ≤ ‖x‖ * ‖L y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖L‖ * ‖y‖) := mul_le_mul_of_nonneg_left (L.le_opNorm y) (norm_nonneg x)
    _ = ‖x‖ * ‖L‖ * ‖y‖ := (mul_assoc _ _ _).symm

private theorem condensed_bound {n d : ℕ} {A : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ}
    {side : Fin n → Bool} (hDiag : ∀ i, (block A i i).PosSemidef)
    (hSide : ∀ i j, i ≠ j → side i = side j → block A i j = 0)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    let signedNorm := fun i => if side i then ‖x i‖ else -‖x i‖
    ∀ i j, signedNorm i * condensed A i j * signedNorm j ≤
      (x i).ofLp ⬝ᵥ (block A i j *ᵥ (x j).ofLp) := by
  intro signedNorm i j
  by_cases hij : i = j
  · subst j
    have h : signedNorm i * condensed A i i * signedNorm i = leastGain (block A i i) * ‖x i‖ ^ 2 := by
      dsimp [signedNorm, condensed]
      simp only [if_true]
      cases side i <;> simp <;> ring
    rw [h]
    exact diagonal_block_bound (hDiag i) (x i)
  by_cases hs : side i = side j
  · simp [condensed, hij, hSide i j hij hs]
  have h : signedNorm i * condensed A i j * signedNorm j =
      -(‖x i‖ * ‖(block A i j).toEuclideanLin.toContinuousLinearMap‖ * ‖x j‖) := by
    cases hi : side i <;> cases hj : side j <;> simp_all [signedNorm, condensed]
  rw [h]
  exact off_diagonal_block_bound _ _ _

end OMA.P_mo_281165

open Matrix OMA.S_mo_281165 OMA.P_mo_281165

theorem OMA.solution : type_of% @OMA.S_mo_281165.main := by
  intro n d A side hA hDiag hSide hM
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA
  intro v
  rw [star_trivial]
  let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun j => v (i, j))
  let y : Fin n → ℝ := fun i => if side i then ‖x i‖ else -‖x i‖
  calc
    0 ≤ y ⬝ᵥ (condensed A *ᵥ y) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg y
    _ = ∑ i, ∑ j, y i * condensed A i j * y j := by
      simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i, ∑ j, (x i).ofLp ⬝ᵥ (block A i j *ᵥ (x j).ofLp) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        condensed_bound hDiag hSide x i j
    _ = v ⬝ᵥ (A *ᵥ v) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum, block, submatrix_apply, x]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
