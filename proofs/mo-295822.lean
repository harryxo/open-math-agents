import OMAStatements.S_mo_295822
import Mathlib

namespace OMA.P_mo_295822

open OMA.S_mo_295822

private theorem not_proportional {K : Type*} [Field K] [Algebra ℚ K]
    (σ : K ≃ₐ[ℚ] K) (v : Fin 3 → K) (hzero : v 0 = 1)
    (hmoved : σ (v 1) ≠ v 1) : ¬ ProportionalToRational v := by
  rintro ⟨c, r, hr⟩
  have h : σ (v 1) * v 0 = v 1 * σ (v 0) := by
    rw [hr 0, hr 1]
    simp only [map_mul, σ.commutes]
    ring
  exact hmoved (by simpa only [hzero, map_one, mul_one] using h)

end OMA.P_mo_295822

open OMA.P_mo_295822

theorem OMA.solution : type_of% @OMA.S_mo_295822.main := by
  intro K _ _ _ _ hdegree
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 3 :=
    (IsGalois.card_aut_eq_finrank ℚ K).trans hdegree
  haveI : Nontrivial (K ≃ₐ[ℚ] K) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
  obtain ⟨a, ha⟩ : ∃ a : K, σ a ≠ a := by
    by_contra! h
    exact hσ (AlgEquiv.ext fun z => h z)
  have hσpow : σ ^ 3 = 1 := by
    rw [← hcard]
    exact pow_card_eq_one'
  have hσthree (z : K) : σ (σ (σ z)) = z := by
    calc
      σ (σ (σ z)) = ((σ * σ) * σ) z := rfl
      _ = (σ ^ 3) z := by rw [pow_succ σ 2, pow_two]
      _ = z := by simp only [hσpow, AlgEquiv.one_apply]
  let t := a * σ a
  -- This inverts twice the sum of the identity and σ on t.
  let b := (t - σ t + σ (σ t)) / 4
  have hb : σ b = (σ t - σ (σ t) + t) / 4 := by
    simp only [b, map_div₀, map_add, map_sub, map_ofNat, hσthree]
  let y : Fin 3 → K := ![1, a, b]
  refine ⟨σ, hσ, fun i => σ (y i), y, fun _ => rfl, ?_, ?_, ?_⟩
  · change 2 * σ b * 1 - σ a * a + 2 * σ (1 : K) * b = 0
    rw [map_one, hb]
    dsimp only [b, t]
    have hfour : (4 : K) ≠ 0 := by
      intro h
      have hrat : (4 : ℚ) = 0 := (algebraMap ℚ K).injective
        (by simpa only [map_ofNat, map_zero] using h)
      norm_num at hrat
    field_simp [hfour] <;> ring
  · apply not_proportional σ
    · exact map_one σ
    · exact fun h => ha (σ.injective h)
  · exact not_proportional σ y rfl ha
