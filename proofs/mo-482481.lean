import OMAStatements.S_mo_482481
import Mathlib

namespace OMA.P_mo_482481

open Matrix Module OrderDual Polynomial

private def splitFin (n : ℕ) : Fin (n + 1) ≃ Fin 1 ⊕ Fin n where
  toFun := Fin.cases (Sum.inl 0) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv i := by
    rcases i with i | i
    · exact congrArg Sum.inl (Subsingleton.elim 0 i)
    · rfl

/-- A split characteristic polynomial gives an upper triangular basis with the roots
in the specified order, including their multiplicities. -/
private theorem triangularBasis {K : Type*} [Field K] (n : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    finrank K V = n → ∀ (f : Module.End K V) (ev : Fin n → K),
    f.charpoly = ∏ i, (X - C (ev i)) →
    ∃ b : Basis (Fin n) K V,
      (LinearMap.toMatrix b b f).IsUpperTriangular ∧
        ∀ i, LinearMap.toMatrix b b f i i = ev i := by
  classical
  induction n with
  | zero =>
    intro V _ _ _ hdim f ev h
    refine ⟨Module.finBasisOfFinrankEq K V hdim, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | succ n ih =>
    intro V _ _ _ hdim f ev h
    rw [Fin.prod_univ_succ] at h
    have hroot : f.charpoly.IsRoot (ev 0) := by
      rw [h, Polynomial.IsRoot, Polynomial.eval_mul]
      simp
    obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hroot).exists_hasEigenvector
    obtain ⟨hfv, hv0⟩ := Module.End.hasEigenvector_iff.mp hv
    let P : Submodule K V := K ∙ v
    obtain ⟨Q, hPQ⟩ := P.exists_isCompl
    have hP : finrank K P = 1 := finrank_span_singleton hv0
    have hQ : finrank K Q = n := by
      have hdim' := Submodule.finrank_add_eq_of_isCompl hPQ
      rw [hP, hdim] at hdim'
      omega
    let e := P.prodEquivOfIsCompl Q hPQ
    let g : Module.End K (P × Q) := e.symm.conj f
    let D : Module.End K Q := (LinearMap.snd K P Q).comp (g.comp (LinearMap.inr K P Q))
    have hg (p : P) : g (p, 0) = (ev 0 • p, 0) := by
      have hp : f (p : V) = ev 0 • (p : V) := by
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp p.property
        rw [← ha, map_smul, Module.End.mem_eigenspace_iff.mp hfv, smul_comm a (ev 0)]
      change e.symm (f (e (p, 0))) = _
      rw [Submodule.coe_prodEquivOfIsCompl']
      simp only [Submodule.coe_zero, add_zero, hp]
      exact Submodule.prodEquivOfIsCompl_symm_apply_left P Q hPQ (ev 0 • p)
    let bP : Basis (Fin 1) K P := Module.finBasisOfFinrankEq K P hP
    have blocks (bQ : Basis (Fin n) K Q) :
        LinearMap.toMatrix (bP.prod bQ) (bP.prod bQ) g =
          Matrix.fromBlocks (Matrix.diagonal fun _ : Fin 1 => ev 0)
            (Matrix.of fun _ j => bP.repr (g (0, bQ j)).1 0)
            0 (LinearMap.toMatrix bQ bQ D) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · have hij : i = j := Subsingleton.elim _ _
        subst j
        simp [LinearMap.toMatrix_apply, hg]
      · have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simp [LinearMap.toMatrix_apply]
      · simp [LinearMap.toMatrix_apply, hg]
      · simp [LinearMap.toMatrix_apply, D]
    have hD : D.charpoly = ∏ i : Fin n, (X - C (ev i.succ)) := by
      let bQ := Module.finBasisOfFinrankEq K Q hQ
      have hfact : f.charpoly = (X - C (ev 0)) * D.charpoly := by
        rw [← e.symm.charpoly_conj f, ← LinearMap.charpoly_toMatrix g (bP.prod bQ),
          blocks, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_diagonal,
          LinearMap.charpoly_toMatrix D bQ, Fin.prod_univ_one]
      exact mul_left_cancel₀ (X_sub_C_ne_zero _) (hfact.symm.trans h)
    obtain ⟨bQ, htri, hdiag⟩ := ih hQ D (fun i => ev i.succ) hD
    let b := ((bP.prod bQ).map e).reindex (splitFin n).symm
    have hentry (i j : Fin (n + 1)) :
        LinearMap.toMatrix b b f i j =
          LinearMap.toMatrix (bP.prod bQ) (bP.prod bQ) g (splitFin n i) (splitFin n j) := by
      simp [b, g, LinearMap.toMatrix_apply, Basis.reindex_apply,
        Basis.map]
    refine ⟨b, ?_, ?_⟩
    · intro i j hij
      rw [hentry, blocks]
      revert hij
      refine Fin.cases ?_ (fun j => ?_) j
      · refine Fin.cases ?_ (fun i => ?_) i <;> intro hij
        · exact (lt_irrefl _ hij).elim
        · rfl
      · refine Fin.cases ?_ (fun i => ?_) i <;> intro hij
        · exact (not_lt_of_ge (Fin.zero_le _) hij).elim
        · exact htri (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      rw [hentry, blocks]
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [splitFin]
      · exact hdiag i

private abbrev ad {K : Type*} [Field K] {ι : Type*} [Fintype ι] (A : Matrix ι ι K) :
    Module.End K (Matrix ι ι K) := LinearMap.mulLeft K A - LinearMap.mulRight K A

private def matrixEntries (K ι : Type*) [Field K] :
    Matrix ι ι K ≃ₗ[K] ((ι ×ₗ ιᵒᵈ) → K) where
  toFun A p := A (ofLex p).1 (ofDual (ofLex p).2)
  invFun f := Matrix.of fun i j => f (toLex (i, toDual j))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def orderedIndices (ι : Type*) : ι × ι ≃ (ι ×ₗ ιᵒᵈ) :=
  (Equiv.prodCongr (Equiv.refl ι) toDual).trans toLex

private theorem ad_matrix_entry {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (i j k l : ι) :
    let b := Basis.ofEquivFun (matrixEntries K ι)
    LinearMap.toMatrix b b (ad A) (orderedIndices ι (i, j)) (orderedIndices ι (k, l)) =
      ((A * Matrix.single k l 1 : Matrix ι ι K) i j) -
        (Matrix.single k l 1 * A : Matrix ι ι K) i j := by
  dsimp only
  let b := Basis.ofEquivFun (matrixEntries K ι)
  have hb (i j : ι) : b (orderedIndices ι (i, j)) = Matrix.single i j 1 := by
    ext k l
    simp only [b, Basis.coe_ofEquivFun]
    change Pi.single (orderedIndices ι (i, j)) 1 (orderedIndices ι (k, l)) = _
    by_cases hki : k = i <;> by_cases hlj : l = j <;>
      simp [Pi.single_apply, Matrix.single_apply, (orderedIndices ι).injective.eq_iff,
        hki, hlj, eq_comm]
  change LinearMap.toMatrix b b (ad A) _ _ = _
  simp only [LinearMap.toMatrix_apply, hb, ad, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, b, Basis.ofEquivFun_repr_apply]
  rfl

private theorem charpoly_ad_triangular {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι K) (hA : A.IsUpperTriangular) :
    (ad A).charpoly = ∏ i, ∏ j, (X - C (A i i - A j j)) := by
  let b := Basis.ofEquivFun (matrixEntries K ι)
  let M := LinearMap.toMatrix b b (ad A)
  have hM : M.IsUpperTriangular := by
    intro p q
    obtain ⟨⟨i, j⟩, rfl⟩ := (orderedIndices ι).surjective p
    obtain ⟨⟨k, l⟩, rfl⟩ := (orderedIndices ι).surjective q
    intro hpq
    change toLex (k, toDual l) < toLex (i, toDual j) at hpq
    change LinearMap.toMatrix b b (ad A) _ _ = 0
    rw [ad_matrix_entry]
    rcases Prod.Lex.toLex_lt_toLex.mp hpq with h | ⟨h, hj⟩
    · change k < i at h
      by_cases hj : j = l
      · subst l
        simp [hA h, ne_of_gt h]
      · simp [hj, ne_of_gt h]
    · change k = i at h
      change j < l at hj
      subst k
      simp [ne_of_lt hj, hA hj]
  rw [← LinearMap.charpoly_toMatrix (ad A) b, Matrix.charpoly_of_isUpperTriangular M hM,
    ← Fintype.prod_prod_type']
  symm
  refine Fintype.prod_equiv (orderedIndices ι) _ _ ?_
  rintro ⟨i, j⟩
  change X - C (A i i - A j j) = X - C (LinearMap.toMatrix b b (ad A)
    (orderedIndices ι (i, j)) (orderedIndices ι (i, j)))
  rw [ad_matrix_entry]
  simp

private theorem charpoly_ad_of_split {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (ev : Fin n → K)
    (h : A.charpoly = ∏ i, (X - C (ev i))) :
    (ad A).charpoly = ∏ i, ∏ j, (X - C (ev i - ev j)) := by
  classical
  let f := Matrix.toLinAlgEquiv' A
  have hf : f.charpoly = A.charpoly := by
    rw [← LinearMap.charpoly_toMatrix f (Pi.basisFun K (Fin n))]
    exact congrArg Matrix.charpoly (LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' A)
  obtain ⟨b, htri, hdiag⟩ := triangularBasis n (V := Fin n → K) (by simp) f ev (hf.trans h)
  let e := Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)
  have he : e.toLinearEquiv.conj (ad A) = ad (e A) := by
    ext x
    simp [ad]
  rw [← e.toLinearEquiv.charpoly_conj (ad A), he,
    charpoly_ad_triangular (e A) htri]
  simp only [show ∀ i, e A i i = ev i from hdiag]

private theorem ad_map {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    (ad A).charpoly.map (algebraMap F K) =
      (ad (A.map (algebraMap F K))).charpoly := by
  let bF := Basis.ofEquivFun (matrixEntries F (Fin n))
  let bK := Basis.ofEquivFun (matrixEntries K (Fin n))
  rw [← LinearMap.charpoly_toMatrix _ bF, ← LinearMap.charpoly_toMatrix _ bK,
    ← Matrix.charpoly_map]
  congr 1
  ext p q
  obtain ⟨⟨i, j⟩, rfl⟩ := (orderedIndices (Fin n)).surjective p
  obtain ⟨⟨k, l⟩, rfl⟩ := (orderedIndices (Fin n)).surjective q
  rw [Matrix.map_apply, ad_matrix_entry, ad_matrix_entry, map_sub]
  have hs : (Matrix.single k l (1 : F)).map (algebraMap F K) = Matrix.single k l 1 := by
    rw [Matrix.map_single _ _ _ (algebraMap F K), map_one]
  rw [← hs, ← Matrix.map_mul, ← Matrix.map_mul]
  rfl

end OMA.P_mo_482481

theorem OMA.solution : type_of% @OMA.S_mo_482481.main := by
  intro F K _ _ _ n A ev h
  rw [OMA.P_mo_482481.ad_map]
  exact OMA.P_mo_482481.charpoly_ad_of_split _ _ ((Matrix.charpoly_map A (algebraMap F K)).trans h)
