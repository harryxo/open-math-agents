import OMAStatements.S_mo_160889
import Mathlib

namespace OMA.P_mo_160889

open Cardinal

theorem card_lt_dual (p : ℕ) [Fact p.Prime] (D : Type) [Field D] [Infinite D]
    [Algebra (ZMod p) D] : #D < #(D →ₗ[ZMod p] ZMod p) := by
  have hr : Module.rank (ZMod p) D = #D := by
    let b := Module.Free.chooseBasis (ZMod p) D
    have e : #D = #(Module.Free.ChooseBasisIndex (ZMod p) D →₀ ZMod p) :=
      Cardinal.mk_congr b.repr.toEquiv
    haveI : Infinite (Module.Free.ChooseBasisIndex (ZMod p) D) := by
      by_contra h
      rw [not_infinite_iff_finite] at h
      haveI := h
      haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      haveI : Finite (Module.Free.ChooseBasisIndex (ZMod p) D →₀ ZMod p) :=
        Finite.of_injective (fun f => (f : Module.Free.ChooseBasisIndex (ZMod p) D → ZMod p))
          DFunLike.coe_injective
      haveI : Finite D := Finite.of_equiv _ b.repr.toEquiv.symm
      exact not_finite D
    rw [Module.Free.rank_eq_card_chooseBasisIndex, e, Cardinal.mk_finsupp_of_infinite,
      max_eq_left]
    exact le_trans (Cardinal.lt_aleph0_of_finite _).le (Cardinal.aleph0_le_mk _)
  have h0 : ℵ₀ ≤ Module.rank (ZMod p) D := by
    rw [hr]; exact Cardinal.aleph0_le_mk D
  have := rank_lt_rank_dual h0
  rw [rank_dual_eq_card_dual_of_aleph0_le_rank h0, hr] at this
  exact this

theorem exists_ne (p : ℕ) [Fact p.Prime] (D : Type) [Field D] [Infinite D]
    [Algebra (ZMod p) D] (f : D → (D →ₗ[ZMod p] ZMod p)) :
    ∃ g : D →ₗ[ZMod p] ZMod p, ∀ c, f c ≠ g := by
  by_contra h
  push Not at h
  have hs : Function.Surjective f := fun g => h g
  have := Cardinal.mk_le_of_surjective hs
  exact absurd (card_lt_dual p D) (not_lt.2 this)

end OMA.P_mo_160889

open OMA.P_mo_160889 in
theorem OMA.solution : type_of% @OMA.S_mo_160889.main := by
  intro p _ D _ _ _
  obtain ⟨φ1, v, hv⟩ : ∃ φ1 : D →ₗ[ZMod p] ZMod p, ∃ v : D, φ1 v ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : (1 : D) = 0 := (Module.forall_dual_apply_eq_zero_iff (ZMod p) (1 : D)).1
      (fun φ => h φ 1)
    exact one_ne_zero h1
  obtain ⟨φ2, hφ2⟩ := exists_ne p D (fun c => φ1 ∘ₗ LinearMap.mulLeft (ZMod p) c)
  let φ : D × D →ₗ[ZMod p] ZMod p := φ1.coprod φ2
  have hφ : ∀ x y : D, φ (x, y) = φ1 x + φ2 y := fun x y => rfl
  have hsurj : Function.Surjective φ := by
    intro r
    refine ⟨((r / φ1 v) • v, 0), ?_⟩
    rw [hφ, map_smul, map_zero, add_zero, smul_eq_mul, div_mul_cancel₀ _ hv]
  refine ⟨LinearMap.ker φ, ?_, ?_⟩
  · rw [(φ.quotKerEquivOfSurjective hsurj).finrank_eq]
    exact Module.finrank_self (ZMod p)
  · intro U hU
    rw [Submodule.eq_bot_iff]
    rintro ⟨a, b⟩ hz
    have key : ∀ t : D, φ1 (t * a) + φ2 (t * b) = 0 := by
      intro t
      have h1 := hU _ (U.smul_mem t hz)
      rw [LinearMap.mem_ker] at h1
      simpa [hφ] using h1
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha; rfl
      · exfalso
        have := key (v * a⁻¹)
        rw [mul_zero, map_zero, add_zero, mul_assoc, inv_mul_cancel₀ ha, mul_one] at this
        exact hv this
    · exfalso
      apply hφ2 (-(a * b⁻¹))
      ext s
      have := key (s * b⁻¹)
      have hs : s * b⁻¹ * b = s := by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
      rw [hs] at this
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply]
      have e : -(a * b⁻¹) * s = -(s * b⁻¹ * a) := by ring
      rw [e, map_neg]
      linear_combination (-1 : ZMod p) * this
