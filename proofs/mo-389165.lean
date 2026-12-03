import OMAStatements.S_mo_389165
import Mathlib

open scoped ComplexOrder
open OMA.S_mo_389165

namespace OMA.P_mo_389165

private theorem descend_state {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCommCStarAlgebra B] (q : A →⋆ₙₐ[ℂ] B) (φ : A →L[ℂ] ℂ)
    (hcontract : ∀ a, ‖q a‖ ≤ ‖a‖)
    (hlift : ∀ (b : B) (ε : ℝ), 0 < ε → ∃ a, q a = b ∧ ‖a‖ ≤ ‖b‖ + ε)
    (hstate : IsState φ) (hzero : ∀ a, q a = 0 → φ a = 0) :
    ∃ ψ : B →L[ℂ] ℂ, IsState ψ ∧ ∀ a, ψ (q a) = φ a := by
  obtain ⟨hnorm, hpos⟩ := hstate
  have hsurj : Function.Surjective q := by
    intro b
    obtain ⟨a, ha, _⟩ := hlift b 1 zero_lt_one
    exact ⟨a, ha⟩
  have hwell (a a' : A) (h : q a = q a') : φ a = φ a' := by
    have hz : q (a - a') = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (by simpa only [map_sub] using hzero (a - a') hz)
  let lift : B → A := fun b => Classical.choose (hsurj b)
  have hsection (b : B) : q (lift b) = b := Classical.choose_spec (hsurj b)
  let ψ₀ : B →ₗ[ℂ] ℂ := {
    toFun := fun b => φ (lift b)
    map_add' := by
      intro b c
      change φ (lift (b + c)) = φ (lift b) + φ (lift c)
      rw [← map_add]
      apply hwell
      simp [hsection]
    map_smul' := by
      intro r b
      change φ (lift (r • b)) = r • φ (lift b)
      rw [← map_smul]
      apply hwell
      simp [hsection] }
  have hcomp₀ (a : A) : ψ₀ (q a) = φ a := hwell (lift (q a)) a (hsection (q a))
  have hbound (b : B) : ‖ψ₀ b‖ ≤ 1 * ‖b‖ := by
    rw [one_mul]
    by_contra h
    have hlt : ‖b‖ < ‖ψ₀ b‖ := lt_of_not_ge h
    obtain ⟨a, ha, hanorm⟩ := hlift b ((‖ψ₀ b‖ - ‖b‖) / 2) (by linarith)
    have hvalue : ‖ψ₀ b‖ = ‖φ a‖ := by rw [← ha, hcomp₀]
    have hnorma := φ.le_opNorm a
    rw [hnorm, one_mul] at hnorma
    linarith
  let ψ : B →L[ℂ] ℂ := ψ₀.mkContinuous 1 hbound
  have hcomp (a : A) : ψ (q a) = φ a := hcomp₀ a
  have hle : ‖ψ‖ ≤ 1 := ψ₀.mkContinuous_norm_le zero_le_one hbound
  have hge : 1 ≤ ‖ψ‖ := by
    rw [← hnorm]
    refine φ.opNorm_le_bound (norm_nonneg ψ) fun a => ?_
    rw [← hcomp a]
    exact (ψ.le_opNorm (q a)).trans
      (mul_le_mul_of_nonneg_left (hcontract a) (norm_nonneg ψ))
  refine ⟨ψ, ⟨le_antisymm hle hge, ?_⟩, hcomp⟩
  intro b
  obtain ⟨a, rfl⟩ := hsurj b
  rw [← map_star q, ← map_mul q, hcomp]
  exact hpos a

end OMA.P_mo_389165

open OMA.P_mo_389165

theorem OMA.solution : type_of% @OMA.S_mo_389165.main := by
  intro A B _ _ q φ hquot hstate htrace
  constructor
  · rintro ⟨ψ, _, hcomp⟩ a x y
    have hcomm : q (x * y - y * x) = 0 := by simp [mul_comm]
    rw [← hcomp, map_mul q, hcomm, mul_zero, map_zero]
  · intro hcomm
    obtain ⟨hcontract, hlift, hker⟩ := hquot
    -- The trace and its left multiples vanish on this closed two-sided ideal.
    let I : Submodule ℂ A := {
      carrier := {z : A | φ z = 0 ∧ ∀ x : A, φ (x * z) = 0}
      zero_mem' := by simp
      add_mem' := by
        rintro z w ⟨hz, hzm⟩ ⟨hw, hwm⟩
        exact ⟨by simp [hz, hw], fun x => by simp [mul_add, hzm x, hwm x]⟩
      smul_mem' := by
        rintro c z ⟨hz, hzm⟩
        exact ⟨by simp [hz], fun x => by rw [mul_smul_comm]; simp [hzm x]⟩ }
    have hclosed : IsClosed (I : Set A) := by
      rw [show (I : Set A) = {z : A | φ z = 0} ∩ ⋂ x : A, {z : A | φ (x * z) = 0} by
        ext z
        simp [I]]
      exact (isClosed_eq φ.continuous continuous_const).inter (isClosed_iInter fun x =>
        isClosed_eq (φ.continuous.comp (continuous_const.mul continuous_id)) continuous_const)
    have hleft : ∀ x z : A, z ∈ I → x * z ∈ I := by
      rintro x z ⟨_, hz⟩
      exact ⟨hz x, fun w => by simpa only [mul_assoc] using hz (w * x)⟩
    have hright : ∀ x z : A, z ∈ I → z * x ∈ I := by
      rintro x z ⟨_, hz⟩
      refine ⟨(htrace z x).trans (hz x), fun w => ?_⟩
      calc
        φ (w * (z * x)) = φ ((w * z) * x) := by rw [mul_assoc]
        _ = φ (x * (w * z)) := htrace (w * z) x
        _ = 0 := by simpa only [mul_assoc] using hz (x * w)
    have hgen (x y : A) : x * y - y * x ∈ I :=
      ⟨by rw [map_sub, htrace x y, sub_self], fun a => hcomm a x y⟩
    refine descend_state q φ hcontract hlift hstate fun a ha => ?_
    have hmem := (hker a).mp ha I hclosed hleft hright hgen
    exact (show φ a = 0 ∧ ∀ x : A, φ (x * a) = 0 from hmem).1
