import OMAStatements.S_mo_139422
import Mathlib

namespace OMA.P_mo_139422

theorem key {G : Type*} [Group G] [Fintype G] {R : Type*} [CommRing R]
    [MulSemiringAction G R] {P : Type*} [AddCommGroup P] [Module R P] [MulAction G P]
    (hsemi : ∀ (g : G) (r : R) (x : P), g • (r • x) = (g • r) • (g • x))
    (b : P) (hb : ∀ x : P, ∃! r : R, r • b = x) :
    ∃ u : R, IsUnit u ∧
      ∀ (g : G) (c : R), g • b = c • b → (g • u) * c ^ Fintype.card G = u := by
  classical
  have hex : ∀ g : G, ∃ c : R, c • b = g • b := fun g => (hb (g • b)).exists
  choose c hc using hex
  have huniq : ∀ r s : R, r • b = s • b → r = s := by
    intro r s h
    obtain ⟨t, _, ht⟩ := hb (s • b)
    rw [ht r h, ht s rfl]
  have hcoc : ∀ g h : G, c (g * h) = (g • c h) * c g := by
    intro g h
    apply huniq
    rw [hc, mul_smul, ← hc h, hsemi, ← hc g, smul_smul]
  have hc1 : c 1 = 1 := by
    apply huniq
    rw [hc, one_smul, one_smul]
  have hunit : ∀ g : G, IsUnit (c g) := by
    intro g
    have h := hcoc g g⁻¹
    rw [mul_inv_cancel, hc1] at h
    exact ⟨⟨c g, g • c g⁻¹, by rw [mul_comm]; exact h.symm, h.symm⟩, rfl⟩
  refine ⟨∏ h : G, c h, ?_, ?_⟩
  · refine ⟨∏ h : G, (hunit h).unit, ?_⟩
    rw [Units.coe_prod]
    simp
  · intro g d hd
    have hdc : d = c g := huniq _ _ (by rw [hc, hd])
    subst hdc
    rw [Finset.smul_prod', ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    have : ∀ h : G, g • c h * c g = c (g * h) := fun h => (hcoc g h).symm
    simp_rw [this]
    exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

end OMA.P_mo_139422

theorem OMA.solution : type_of% @OMA.S_mo_139422.main := by
  intro G _ _ R _ _ P _ _ _ _ hsemi b hb
  exact OMA.P_mo_139422.key hsemi b hb
