import OMAStatements.S_mo_117927
import Mathlib

namespace OMA.P_mo_117927

open Polynomial IntermediateField

private theorem mem_fixingSubgroup_simple
    {F E : Type*} [Field F] [Field E] [Algebra F E] (α : E) (g : E ≃ₐ[F] E) :
    g ∈ (F⟮α⟯).fixingSubgroup ↔ g α = α := by
  constructor
  · intro hg
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg α
      (mem_adjoin_simple_self F α)
  · intro h
    let L := F⟮α⟯
    have heq : g.toAlgHom.comp L.val = L.val := by
      apply IntermediateField.adjoin_algHom_ext F
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact h
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2
      (fun x hx => DFunLike.congr_fun heq (⟨x, hx⟩ : L))

private theorem exists_generator_fixedField
    {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E]
    (H : Subgroup (E ≃ₐ[F] E)) : ∃ α : E, F⟮α⟯ = fixedField H := by
  have : Algebra.IsSeparable F (fixedField H) :=
    Algebra.isSeparable_tower_bot_of_isSeparable F (fixedField H) E
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F (fixedField H)
  refine ⟨α, ?_⟩
  rw [← lift_adjoin_simple, hα, lift_top]

private theorem exists_primitive_sum
    {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Infinite F] [IsGalois F E]
    (α β : E) (hcommon : ∀ g : E ≃ₐ[F] E, g α = α → g β = β → g = 1) :
    ∃ c : F, F⟮α + algebraMap F E c * β⟯ = ⊤ := by
  classical
  -- Each automorphism moving β rules out at most one coefficient.
  let bad := (Finset.univ.image fun g : E ≃ₐ[F] E => -(g α - α) / (g β - β)).preimage
    (algebraMap F E) (fun _ _ _ _ h => (algebraMap F E).injective h)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
  refine ⟨c, ?_⟩
  let γ := α + algebraMap F E c * β
  suffices h : (F⟮γ⟯).fixingSubgroup = ⊥ by
    rw [← IsGalois.fixedField_fixingSubgroup (F⟮γ⟯), h, fixedField_bot]
  refine le_antisymm ?_ bot_le
  intro g hg
  rw [Subgroup.mem_bot]
  have hfix := (mem_fixingSubgroup_simple γ g).1 hg
  change g (α + algebraMap F E c * β) = α + algebraMap F E c * β at hfix
  simp only [map_add, map_mul, AlgEquiv.commutes] at hfix
  by_cases hb : g β = β
  · exact hcommon g (by simpa only [hb, add_right_cancel_iff] using hfix) hb
  · exfalso
    have hr : -(g α - α) / (g β - β) = algebraMap F E c := by
      apply (div_eq_iff (sub_ne_zero.mpr hb)).2
      linear_combination -hfix
    apply hc
    exact Finset.mem_preimage.mpr (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, hr⟩)

end OMA.P_mo_117927

open OMA.P_mo_117927 Polynomial IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_117927.main := by
  classical
  intro n hn p he
  let E := p.SplittingField
  have : IsGalois ℚ E := by
    refine isGalois_iff.mpr ⟨inferInstance, ?_⟩
    change Normal ℚ p.SplittingField
    convert Polynomial.SplittingField.instNormal p using 1 <;> exact Subsingleton.elim _ _
  obtain ⟨e⟩ := he
  change (E ≃ₐ[ℚ] E) ≃* Equiv.Perm (Fin n) at e
  let base : Fin n := ⟨0, hn⟩
  obtain ⟨σ, hcycle, _⟩ := (Finset.univ : Finset (Fin n)).exists_cycleOn
  have horder : orderOf σ = n := by
    have hperiod (m : ℕ) : σ ^ m = 1 ↔ n ∣ m := by
      constructor
      · intro hm
        have hbase : (σ ^ m) base = base := by simp [hm]
        simpa using (hcycle.pow_apply_eq (Finset.mem_univ base)).1 hbase
      · intro hm
        apply Equiv.ext
        intro x
        change (σ ^ m) x = x
        exact (hcycle.pow_apply_eq (Finset.mem_univ x)).2 (by simpa using hm)
    exact Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr ((hperiod n).2 dvd_rfl))
      ((hperiod _).1 (pow_orderOf_eq_one σ))
  let H := Subgroup.zpowers (e.symm σ)
  let K := (MulAction.stabilizer (Equiv.Perm (Fin n)) base).comap e.toMonoidHom
  -- A power of the full cycle fixing a letter is the identity.
  have hcommon (g) (hgH : g ∈ H) (hgK : g ∈ K) : g = 1 := by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgH
    change (e (e.symm σ ^ m)) base = base at hgK
    rw [map_zpow, e.apply_symm_apply] at hgK
    have hd : (n : ℤ) ∣ m := by
      simpa using (hcycle.zpow_apply_eq (Finset.mem_univ base)).1 hgK
    apply orderOf_dvd_iff_zpow_eq_one.mp
    simpa only [e.symm.orderOf_eq, horder] using hd
  obtain ⟨α, hα⟩ := exists_generator_fixedField H
  obtain ⟨β, hβ⟩ := exists_generator_fixedField K
  obtain ⟨c, hprim⟩ := exists_primitive_sum (F := ℚ) α β (fun g ha hb => hcommon g
    (by simpa only [hα, fixingSubgroup_fixedField] using (mem_fixingSubgroup_simple α g).2 ha)
    (by simpa only [hβ, fixingSubgroup_fixedField] using (mem_fixingSubgroup_simple β g).2 hb))
  have hGal : Nat.card (E ≃ₐ[ℚ] E) = n.factorial := by
    rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
  have hH : Nat.card H = n := by
    change Nat.card (Subgroup.zpowers (e.symm σ)) = n
    rw [Nat.card_zpowers, e.symm.orderOf_eq, horder]
  have hfact : n.factorial = (n - 1).factorial * n := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.factorial_succ, Nat.mul_comm]
  refine ⟨α, algebraMap ℚ E c * β, ?_, ?_, hprim⟩
  · rw [← adjoin.finrank (IsIntegral.of_finite ℚ α), hα,
      finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField]
    apply Nat.eq_of_mul_eq_mul_right hn
    rw [← hH, H.index_mul_card, hGal, hH, ← hfact]
  · rw [(Field.primitive_element_iff_minpoly_natDegree_eq ℚ _).mp hprim,
      ← IsGalois.card_aut_eq_finrank ℚ E, hGal]

