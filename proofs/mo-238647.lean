import OMAStatements.S_mo_238647
import Mathlib

namespace OMA.P_mo_238647

open scoped RealInnerProductSpace
open Module

private theorem exists_unit_perp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (v : Fin k → E) (S : Submodule ℝ E)
    (hd : k < finrank ℝ S) :
    ∃ x : E, x ∈ S ∧ ‖x‖ = 1 ∧ ∀ i, ⟪v i, x⟫ = 0 := by
  let coordinates : S →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun i => ((innerSL ℝ (v i)).toLinearMap).comp S.subtype
  have hker : coordinates.ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (f := coordinates) (by
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hd)
  obtain ⟨z, hz, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hne : (z : E) ≠ 0 := fun h => hz_ne (Subtype.ext h)
  refine ⟨NormedSpace.normalize (z : E), ?_, NormedSpace.norm_normalize hne, ?_⟩
  · change ‖(z : E)‖⁻¹ • (z : E) ∈ S
    exact S.smul_mem _ z.property
  · intro i
    have hzi : ⟪v i, (z : E)⟫ = 0 := congrFun (LinearMap.mem_ker.mp hz) i
    simp [NormedSpace.normalize, real_inner_smul_right, hzi]

private theorem orthonormal_snoc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {v : Fin k → E} {x : E} (hv : Orthonormal ℝ v) (hx : ‖x‖ = 1)
    (hp : ∀ i, ⟪v i, x⟫ = 0) : Orthonormal ℝ (Fin.snoc v x) := by
  apply orthonormal_iff_ite.mpr
  rw [Fin.forall_fin_succ']
  constructor
  · intro i
    rw [Fin.forall_fin_succ']
    constructor
    · intro j
      simpa using orthonormal_iff_ite.mp hv i j
    · simp [hp i]
  · rw [Fin.forall_fin_succ']
    constructor
    · intro j
      simp [Ne.symm (Fin.castSucc_ne_last j), real_inner_comm (v j) x, hp j]
    · simp [real_inner_self_eq_norm_sq, hx]

end OMA.P_mo_238647

theorem OMA.solution : type_of% @OMA.S_mo_238647.main := by
  intro n _ V hV
  have prefixFamily : ∀ k (hk : k ≤ n),
      ∃ v : Fin k → EuclideanSpace ℝ (Fin n), Orthonormal ℝ v ∧
        ∀ i, v i ∈ V (i.castLE hk) := by
    intro k
    induction k with
    | zero =>
        intro hk
        exact ⟨Fin.elim0, Orthonormal.of_isEmpty _, fun i => i.elim0⟩
    | succ k ih =>
        intro hk
        obtain ⟨v, hv, hm⟩ := ih (Nat.le_of_succ_le hk)
        let j : Fin n := (Fin.last k).castLE hk
        have hj : k < Module.finrank ℝ (V j) := Nat.lt_of_succ_le (hV j)
        obtain ⟨x, hx, hnorm, hp⟩ := OMA.P_mo_238647.exists_unit_perp v (V j) hj
        refine ⟨Fin.snoc v x, OMA.P_mo_238647.orthonormal_snoc hv hnorm hp, ?_⟩
        rw [Fin.forall_fin_succ']
        constructor
        · intro i
          simpa only [Fin.snoc_castSucc, Fin.castLE_castSucc] using hm i
        · simpa only [Fin.snoc_last] using hx
  obtain ⟨v, hv, hm⟩ := prefixFamily n le_rfl
  have hs := hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  refine ⟨OrthonormalBasis.mk hv hs.ge, ?_⟩
  intro i
  simpa only [OrthonormalBasis.coe_mk, Fin.castLE_rfl, id_eq] using hm i
