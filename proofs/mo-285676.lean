import OMAStatements.S_mo_285676
import Mathlib

namespace OMA.P_mo_285676

open OMA.S_mo_285676

/-- Contract the two linear factors against the Euclidean metric tensor. -/
private theorem contraction {n : ℕ}
    (σ : Base n →ₗ[ℝ] Module.End ℂ (Spinors n))
    (F : Base n →L[ℝ] Spinors n)
    (a b : OrthonormalBasis (Fin n) ℝ (Base n)) :
    (∑ j, σ (a j) (F (a j))) = ∑ j, σ (b j) (F (b j)) := by
  let β := LinearMap.mk₂ ℝ (fun v w : Base n => σ v (F w))
    (by intro v w u; simp)
    (by intro c v w; simp)
    (by intro v w u; simp)
    (by intro c v w; simp [LinearMap.map_smul_of_tower])
  have ht := (InnerProductSpace.canonicalCovariantTensor_eq_sum (Base n) a).symm.trans
    (InnerProductSpace.canonicalCovariantTensor_eq_sum (Base n) b)
  have h := congrArg (TensorProduct.lift β) ht
  simpa only [map_sum, TensorProduct.lift.tmul, β, LinearMap.mk₂_apply] using h

theorem answer (n : ℕ) (ρ : Representation n)
    (g : spinGroup (euclideanQuadratic n)) (q : Base n ≃ₗᵢ[ℝ] Base n)
    (hq : ∀ v : Base n, CliffordAlgebra.ι (euclideanQuadratic n) (q v) *
      (g : CliffordAlgebra _) = (g : CliffordAlgebra _) *
        CliffordAlgebra.ι (euclideanQuadratic n) v)
    (f : Base n → Spinors n) (hf : ContDiff ℝ ⊤ f) (x : Base n) :
    dirac ρ (fun y => ρ (g : CliffordAlgebra _) (f (q.symm y))) x =
      ρ (g : CliffordAlgebra _) (dirac ρ f (q.symm x)) := by
  let S₀ := ρ (g : CliffordAlgebra _)
  let S : Spinors n →L[ℝ] Spinors n :=
    LinearMap.toContinuousLinearMap (LinearMap.restrictScalars ℝ S₀)
  let Q : Base n →L[ℝ] Base n := q.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let F := fderiv ℝ f (q.symm x)
  have hf' : HasFDerivAt f F (q.symm x) :=
    (hf.differentiable (by simp) (q.symm x)).hasFDerivAt
  have hd : fderiv ℝ (fun y => S₀ (f (q.symm y))) x = S.comp (F.comp Q) := by
    have h : HasFDerivAt (fun y => S₀ (f (q.symm y))) (S.comp (F.comp Q)) x :=
      (S.hasFDerivAt (x := f (q.symm x))).comp x (hf'.comp x Q.hasFDerivAt)
    exact h.fderiv
  let σ := ρ.toLinearMap.comp (CliffordAlgebra.ι (euclideanQuadratic n))
  have hσ (v : Base n) : σ v * S₀ = S₀ * σ (q.symm v) := by
    change ρ (CliffordAlgebra.ι (euclideanQuadratic n) v) * ρ (g : CliffordAlgebra _) =
      ρ (g : CliffordAlgebra _) * ρ (CliffordAlgebra.ι (euclideanQuadratic n) (q.symm v))
    simpa only [q.apply_symm_apply, map_mul] using congrArg ρ (hq (q.symm v))
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  change (∑ j, σ (b j) (fderiv ℝ (fun y => S₀ (f (q.symm y))) x (b j))) =
    S₀ (∑ j, σ (b j) (F (b j)))
  rw [hd]
  calc
    _ = S₀ (∑ j, σ (q.symm (b j)) (F (q.symm (b j)))) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact LinearMap.congr_fun (hσ (b j)) (F (q.symm (b j)))
    _ = _ := by
      apply congrArg S₀
      simpa only [OrthonormalBasis.map_apply] using contraction σ F (b.map q.symm) b

end OMA.P_mo_285676

theorem OMA.solution : type_of% @OMA.S_mo_285676.main := by
  exact OMA.P_mo_285676.answer
