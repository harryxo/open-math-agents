import OMAStatements.S_mo_293903
import Mathlib

open Cardinal

namespace OMA.P_mo_293903

theorem card_basis {L M : Type} [Field L] [Field M] [Algebra L M] [IsAlgClosed M]
    (hM : ℵ₀ < #M) (hLM : #L < #M) (s : Set M)
    (hs : IsTranscendenceBasis L ((↑) : s → M)) : #s = #M := by
  apply le_antisymm (Cardinal.mk_set_le s)
  have h := IsAlgClosed.cardinal_le_max_transcendence_basis' _ hs
  by_contra hlt
  push_neg at hlt
  have : max (max #L #s) ℵ₀ < #M := max_lt (max_lt hLM hlt) hM
  exact absurd (lt_of_le_of_lt h this) (lt_irrefl _)

theorem key {L M N : Type} [Field L] [Field M] [Field N] [Algebra L M] [Algebra L N]
    [IsAlgClosed M] [IsAlgClosed N] (hM : ℵ₀ < #M) (hLM : #L < #M) (hMN : #M = #N) :
    ∃ σ : M ≃+* N, ∀ x, σ (algebraMap L M x) = algebraMap L N x := by
  obtain ⟨s1, h1⟩ := exists_isTranscendenceBasis L M
  obtain ⟨s2, h2⟩ := exists_isTranscendenceBasis L N
  have c1 := card_basis hM hLM s1 h1
  have c2 := card_basis (hMN ▸ hM) (hMN ▸ hLM) s2 h2
  obtain ⟨e⟩ := Cardinal.eq.1 (c1.trans (hMN.trans c2.symm))
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ h1
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ h2
  let φ : Algebra.adjoin L (Set.range ((↑) : s1 → M)) ≃ₐ[L]
      Algebra.adjoin L (Set.range ((↑) : s2 → N)) :=
    h1.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv L e).trans h2.1.aevalEquiv)
  let σ : M ≃+* N := IsAlgClosure.equivOfEquiv M N φ.toRingEquiv
  refine ⟨σ, ?_⟩
  intro x
  have hx : algebraMap L M x = algebraMap (Algebra.adjoin L (Set.range ((↑) : s1 → M))) M
      (algebraMap L _ x) := rfl
  rw [hx, IsAlgClosure.equivOfEquiv_algebraMap]
  simp

abbrev FF (K : Type) [Field K] : Type := FractionRing (MvPolynomial ℕ K)

abbrev PP (K : Type) [Field K] : Type := FractionRing (MvPolynomial (Set (FF K)) (FF K))

abbrev BigM (K : Type) [Field K] : Type := AlgebraicClosure (PP K)

noncomputable def toPP (K : Type) [Field K] : MvPolynomial (Set (FF K)) (FF K) →+* BigM K :=
  (algebraMap (PP K) (BigM K)).comp (algebraMap (MvPolynomial (Set (FF K)) (FF K)) (PP K))

noncomputable def g0 (K : Type) [Field K] : FF K →+* BigM K :=
  (toPP K).comp (algebraMap (FF K) (MvPolynomial (Set (FF K)) (FF K)))

theorem toPP_injective (K : Type) [Field K] : Function.Injective (toPP K) :=
  (algebraMap (PP K) (BigM K)).injective.comp
    (IsFractionRing.injective (MvPolynomial (Set (FF K)) (FF K)) (PP K))

theorem card_set_le (K : Type) [Field K] : #(Set (FF K)) ≤ #(BigM K) :=
  Cardinal.mk_le_of_injective (f := fun t => toPP K (MvPolynomial.X t))
    ((toPP_injective K).comp (MvPolynomial.X_injective))

theorem card_FF_lt (K : Type) [Field K] : #(FF K) < #(BigM K) := by
  have h := Cardinal.cantor #(FF K)
  rw [← Cardinal.mk_set] at h
  exact lt_of_lt_of_le h (card_set_le K)

end OMA.P_mo_293903

open OMA.P_mo_293903 in
theorem OMA.solution : type_of% @OMA.S_mo_293903.main := by
  intro K L _ _ _ _ δ₁ δ₂
  letI : Algebra K (BigM K) := ((g0 K).comp (algebraMap K (FF K))).toAlgebra
  let j : FF K →ₐ[K] BigM K := { g0 K with commutes' := fun _ => rfl }
  have hinfF : ℵ₀ ≤ #(FF K) := by
    haveI : Infinite (FF K) := Infinite.of_injective _ (algebraMap K (FF K)).injective
    exact Cardinal.aleph0_le_mk _
  have hLF : #L ≤ #(FF K) := Cardinal.mk_le_of_injective (δ₁ : L →+* FF K).injective
  have hM : ℵ₀ < #(BigM K) := lt_of_le_of_lt hinfF (card_FF_lt K)
  have hLM : #L < #(BigM K) := lt_of_le_of_lt hLF (card_FF_lt K)
  let f : L →+* BigM K := (g0 K).comp (δ₁ : L →+* FF K)
  let g : L →+* BigM K := (g0 K).comp (δ₂ : L →+* FF K)
  obtain ⟨τ, hτ0⟩ := @key L (BigM K) (BigM K) _ _ _ f.toAlgebra g.toAlgebra _ _ hM hLM rfl
  have hτ : ∀ x, τ (f x) = g x := fun x => hτ0 x
  have hK : ∀ k : K, τ (algebraMap K (BigM K) k) = algebraMap K (BigM K) k := by
    intro k
    have e1 : algebraMap K (BigM K) k = f (algebraMap K L k) := by
      show g0 K (algebraMap K (FF K) k) = g0 K (δ₁ (algebraMap K L k))
      rw [AlgHom.commutes]
    have e2 : algebraMap K (BigM K) k = g (algebraMap K L k) := by
      show g0 K (algebraMap K (FF K) k) = g0 K (δ₂ (algebraMap K L k))
      rw [AlgHom.commutes]
    calc τ (algebraMap K (BigM K) k) = τ (f (algebraMap K L k)) := by
          rw [← e1]
      _ = g (algebraMap K L k) := hτ _
      _ = algebraMap K (BigM K) k := e2.symm
  refine ⟨BigM K, inferInstance, inferInstance, j, AlgEquiv.ofRingEquiv (f := τ) hK, ?_⟩
  intro x
  exact hτ x
