import OMAStatements.S_mo_90518
import Mathlib

open MvPolynomial OMA.S_mo_90518

namespace OMA.P_mo_90518

private abbrev includeVariable : QuarticVariable → Fin 5 := Subtype.val

private noncomputable def removeVariable (k : Type*) [Field k] :
    MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial QuarticVariable k :=
  killCompl (show Function.Injective includeVariable from Subtype.val_injective)

private theorem remove_X_two (k : Type*) [Field k] :
    removeVariable k (X 2) = 0 := by
  classical
  simp [removeVariable, killCompl]

private theorem remove_X_other (k : Type*) [Field k] (i : QuarticVariable) :
    removeVariable k (X i.val) = X i := by
  simpa only [removeVariable, rename_X] using
    (killCompl_rename_app (R := k)
      (show Function.Injective includeVariable from Subtype.val_injective) (X i))

private theorem difference_mem_hyperplane (k : Type*) [Field k]
    (p : MvPolynomial (Fin 5) k) :
    p - rename includeVariable (removeVariable k p) ∈ hyperplaneIdeal k := by
  let q := Ideal.Quotient.mk (hyperplaneIdeal k)
  let projection := (rename includeVariable).comp (removeVariable k)
  have hq : q.comp projection.toRingHom = q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change q (rename includeVariable (removeVariable k (C r))) = q (C r)
      rw [show removeVariable k (C r) = C r from killCompl_C _ _, rename_C]
    · intro i
      change q (rename includeVariable (removeVariable k (X i))) = q (X i)
      by_cases hi : i = 2
      · subst i
        rw [remove_X_two, map_zero, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton_self (X 2))).symm
      · rw [remove_X_other k ⟨i, hi⟩, rename_X]
  exact (Ideal.Quotient.eq (I := hyperplaneIdeal k)).mp (RingHom.congr_fun hq p).symm

private noncomputable def extendedParam (k : Type*) [Field k] :
    MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 2) k :=
  (quarticParam k).comp (removeVariable k)

private theorem extendedParam_X_zero (k : Type*) [Field k] :
    extendedParam k (X 0) ≠ 0 := by
  change quarticParam k (removeVariable k (X 0)) ≠ 0
  rw [show removeVariable k (X 0) = X (⟨0, by decide⟩ : QuarticVariable) from
    remove_X_other k ⟨0, by decide⟩]
  simp [quarticParam, X_ne_zero]

private theorem extended_kernel (k : Type*) [Field k] :
    quarticRelations k ⊔ hyperplaneIdeal k = RingHom.ker (extendedParam k).toRingHom := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rw [quarticRelations, Ideal.map_le_iff_le_comap]
    intro p hp
    change quarticParam k (removeVariable k (rename includeVariable p)) = 0
    rw [removeVariable, killCompl_rename_app]
    change (quarticParam k).toRingHom p = 0
    exact RingHom.mem_ker.mp hp
  · apply Ideal.span_le.mpr
    rintro _ rfl
    change quarticParam k (removeVariable k (X 2)) = 0
    rw [remove_X_two, map_zero]
  · intro p hp
    have hremove : removeVariable k p ∈ RingHom.ker (quarticParam k).toRingHom := hp
    have hre : rename includeVariable (removeVariable k p) ∈ quarticRelations k :=
      Ideal.mem_map_of_mem _ hremove
    have hdiff := difference_mem_hyperplane k p
    have hs := Ideal.add_mem (quarticRelations k ⊔ hyperplaneIdeal k)
      (Ideal.mem_sup_left hre) (Ideal.mem_sup_right hdiff)
    have hsum : rename includeVariable (removeVariable k p) +
        (p - rename includeVariable (removeVariable k p)) = p := by ring
    rwa [hsum] at hs

end OMA.P_mo_90518

open OMA.P_mo_90518

theorem OMA.solution : type_of% @OMA.S_mo_90518.main := by
  intro k _ p
  constructor
  · rintro ⟨n, hn⟩
    have hx : X 0 ∈ irrelevantIdeal k := Ideal.subset_span ⟨0, rfl⟩
    have hpow := hn _ (Ideal.pow_mem_pow hx n)
    have hle : definingIdeal k ≤ quarticRelations k ⊔ hyperplaneIdeal k :=
      sup_le le_sup_left (Ideal.mul_le_left.trans le_sup_right)
    have hker : X 0 ^ n * p ∈ RingHom.ker (extendedParam k).toRingHom := by
      rw [← extended_kernel]
      exact hle hpow
    rw [extended_kernel]
    apply RingHom.mem_ker.mpr
    change extendedParam k p = 0
    have hprod : (extendedParam k (X 0)) ^ n * extendedParam k p = 0 := by
      change ((extendedParam k).toRingHom (X 0)) ^ n * (extendedParam k).toRingHom p = 0
      simpa only [RingHom.mem_ker, map_mul, map_pow] using hker
    exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ (extendedParam_X_zero k))
  · intro hp
    refine ⟨1, fun q hq => ?_⟩
    rw [pow_one] at hq
    have hle : irrelevantIdeal k * (quarticRelations k ⊔ hyperplaneIdeal k) ≤ definingIdeal k := by
      rw [Ideal.mul_sup, definingIdeal, mul_comm (irrelevantIdeal k) (hyperplaneIdeal k)]
      exact sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right
    exact hle (Ideal.mul_mem_mul hq hp)
