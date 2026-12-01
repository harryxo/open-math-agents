import OMAStatements.S_mo_300871
import Mathlib

open scoped Matrix.Norms.Elementwise

namespace OMA.P_mo_300871

private theorem dual_is_frame {n m : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin n) (Fin m) ℝ)
    (h : F * E = (1 : Matrix (Fin n) (Fin n) ℝ)) : Function.Injective (Matrix.toLin' F.transpose) := by
  have heq : (Matrix.toLin' E.transpose).comp (Matrix.toLin' F.transpose) = LinearMap.id := by
    rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul, h, Matrix.transpose_one, Matrix.toLin'_one]
  exact (show Function.LeftInverse (Matrix.toLin' E.transpose) (Matrix.toLin' F.transpose)
    from fun x => LinearMap.congr_fun heq x).injective

end OMA.P_mo_300871

theorem OMA.solution : type_of% @OMA.S_mo_300871.main := by
  intro n m _ E hE
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' E)
    (LinearMap.ker_eq_bot.mpr hE)
  let F₀ := LinearMap.toMatrix' g
  have hF₀ : F₀ * E = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    apply Matrix.toLin'.injective
    simpa only [Matrix.toLin'_mul, Matrix.toLin'_one, F₀, Matrix.toLin'_toMatrix'] using hg
  let M := Matrix (Fin n) (Fin m) ℝ
  let N := Matrix (Fin n) (Fin n) ℝ
  let T : M →ₗ[ℝ] N := mulRightLinearMap (Fin n) ℝ E
  have hsurj : Function.Surjective T := by
    intro G
    refine ⟨G * F₀, ?_⟩
    change (G * F₀) * E = G
    rw [Matrix.mul_assoc, hF₀, Matrix.mul_one]
  have hM : Module.finrank ℝ M = n * m := by simp [M, Module.finrank_matrix]
  have hN : Module.finrank ℝ N = n * n := by simp [N, Module.finrank_matrix]
  have hdim : Module.finrank ℝ T.ker = n * (m - n) := by
    have h := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hM, hN] at h
    rw [Nat.mul_sub]
    omega
  let b := (Module.finBasis ℝ T.ker).reindex (finCongr hdim)
  let V := Fin (n * (m - n)) → ℝ
  let e : T.ker ≃ₗ[ℝ] V := b.equivFun
  let L : V →ₗ[ℝ] M := T.ker.subtype.comp e.symm.toLinearMap
  let r := T.ker.subtype.leftInverse
  let H : M →ₗ[ℝ] V := e.toLinearMap.comp r
  have hL (x : V) : L x * E = (0 : N) := (e.symm x).property
  have hHL (x : V) : H (L x) = x := by
    change e (r (T.ker.subtype (e.symm x))) = x
    rw [show r (T.ker.subtype (e.symm x)) = e.symm x from
      LinearMap.leftInverse_apply_of_inj T.ker.ker_subtype (e.symm x), e.apply_symm_apply]
  let param (x : V) : M := F₀ + L x
  let coord (F : M) : V := H (F - F₀)
  refine ⟨param, coord, ?_, ?_, ?_, ?_⟩
  · ext F
    constructor
    · rintro ⟨x, rfl⟩
      have h : param x * E = (1 : N) := by
        change (F₀ + L x) * E = (1 : N)
        rw [Matrix.add_mul, hF₀, hL, add_zero]
      exact ⟨h, OMA.P_mo_300871.dual_is_frame E _ h⟩
    · rintro ⟨h, _⟩
      let a : T.ker := ⟨F - F₀, by
        change (F - F₀) * E = (0 : N)
        rw [Matrix.sub_mul, h, hF₀, sub_self]⟩
      refine ⟨e a, ?_⟩
      change F₀ + (e.symm (e a) : M) = F
      rw [e.symm_apply_apply]
      change F₀ + (F - F₀) = F
      abel
  · intro x
    change H (F₀ + L x - F₀) = x
    rw [add_comm F₀, add_sub_cancel_right, hHL]
  · exact contDiff_const.add (LinearMap.toContinuousLinearMap L).contDiff
  · exact (LinearMap.toContinuousLinearMap H).contDiff.comp (contDiff_id.sub contDiff_const)
