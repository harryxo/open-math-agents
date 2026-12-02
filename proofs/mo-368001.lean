import OMAStatements.S_mo_368001
import Mathlib

open OMA.S_mo_368001

theorem OMA.solution : type_of% @OMA.S_mo_368001.main := by
  intro n φ ρ _
  let t := Multiplicative.ofAdd (1 : ℤ)
  constructor
  · rintro ⟨σ, hσ⟩
    have hrestrict (a : FreeGroup (Fin n)) :
        σ (SemidirectProduct.inl a) = ρ a :=
      DFunLike.congr_fun hσ a
    refine ⟨σ (SemidirectProduct.inr t), fun i => ?_⟩
    have hconj :
        σ (SemidirectProduct.inl (cyclicAction φ t (FreeGroup.of i))) =
          σ (SemidirectProduct.inr t * SemidirectProduct.inl (FreeGroup.of i) *
            SemidirectProduct.inr t⁻¹) :=
      congrArg σ (SemidirectProduct.inl_aut (φ := cyclicAction φ) t (FreeGroup.of i))
    simp only [map_mul, map_inv, hrestrict] at hconj
    simpa [t, cyclicAction] using hconj.symm
  · rintro ⟨h, hh⟩
    have hgen : ρ.comp φ.toMonoidHom = (MulAut.conj h).toMonoidHom.comp ρ :=
      FreeGroup.ext_hom _ _ fun i => (hh i).symm
    let hZ : Multiplicative ℤ →* (ℝ ≃o ℝ) := zpowersHom _ h
    let φZ := cyclicAction φ
    let ψZ := MulAut.conj.comp hZ
    -- The exponents for which the two actions intertwine form a subgroup.
    let compatible : Subgroup (Multiplicative ℤ) :=
      { carrier := {k | ∀ a, ρ (φZ k a) = ψZ k (ρ a)}
        one_mem' := by
          change ∀ a, ρ (φZ 1 a) = ψZ 1 (ρ a)
          simp
        mul_mem' := by
          intro k l hk hl a
          change ∀ a, ρ (φZ k a) = ψZ k (ρ a) at hk
          change ∀ a, ρ (φZ l a) = ψZ l (ρ a) at hl
          change ρ (φZ (k * l) a) = ψZ (k * l) (ρ a)
          simp only [map_mul, MulAut.mul_apply]
          rw [hk, hl]
        inv_mem' := by
          intro k hk a
          change ∀ a, ρ (φZ k a) = ψZ k (ρ a) at hk
          change ρ (φZ k⁻¹ a) = ψZ k⁻¹ (ρ a)
          simp only [map_inv]
          apply (ψZ k).injective
          rw [MulAut.apply_inv_self, ← hk, MulAut.apply_inv_self] }
    have ht : t ∈ compatible := by
      change ∀ a, ρ (φZ t a) = ψZ t (ρ a)
      intro a
      simpa [t, φZ, ψZ, hZ, cyclicAction] using DFunLike.congr_fun hgen a
    have hintertwine (k : Multiplicative ℤ) :
        ρ.comp (φZ k).toMonoidHom = (MulAut.conj (hZ k)).toMonoidHom.comp ρ := by
      have hpower : t ^ k.toAdd = k := by
        change Multiplicative.ofAdd (1 : ℤ) ^ k.toAdd = k
        rw [← Int.ofAdd_mul, one_mul, ofAdd_toAdd]
      have hk : k ∈ compatible := hpower ▸ compatible.zpow_mem ht k.toAdd
      apply MonoidHom.ext
      exact hk
    exact ⟨SemidirectProduct.lift ρ hZ hintertwine,
      SemidirectProduct.lift_comp_inl ρ hZ hintertwine⟩
