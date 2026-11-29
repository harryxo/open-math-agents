import OMAStatements.S_mo_264852
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_264852.main := by
  intro n m A B C hA hC hCunit
  let S := A + B * C⁻¹ * Bᵀ
  change IsUnit S ↔ _
  have act (x : Fin n → ℝ) :
      S *ᵥ x = A *ᵥ x + B *ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) := by
    simp only [S, add_mulVec, ← mulVec_mulVec]
  have kernel (x : Fin n → ℝ) :
      S *ᵥ x = 0 ↔ A *ᵥ x = 0 ∧ Bᵀ *ᵥ x = 0 := by
    constructor
    · intro hx
      have hCinv : C⁻¹.PosDef := (hC.posDef_iff_isUnit.mpr hCunit).inv
      have ha : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x
      have hc : 0 ≤ (Bᵀ *ᵥ x) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) := by
        simpa only [star_trivial] using hCinv.posSemidef.dotProduct_mulVec_nonneg (Bᵀ *ᵥ x)
      have hsum : x ⬝ᵥ (A *ᵥ x) + (Bᵀ *ᵥ x) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) = 0 := by
        calc
          _ = x ⬝ᵥ (S *ᵥ x) := by
            rw [act, dotProduct_add, dotProduct_mulVec x B,
              ← vecMul_transpose Bᵀ, transpose_transpose]
          _ = 0 := by rw [hx, dotProduct_zero]
      have haZero : x ⬝ᵥ (A *ᵥ x) = 0 := by linarith
      have hcZero : (Bᵀ *ᵥ x) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) = 0 := by linarith
      refine ⟨(hA.dotProduct_mulVec_zero_iff x).mp ?_, ?_⟩
      · simpa only [star_trivial] using haZero
      · by_contra hb
        have hp : 0 < (Bᵀ *ᵥ x) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) := by
          simpa only [star_trivial] using hCinv.dotProduct_mulVec_pos hb
        rw [hcZero] at hp
        exact (lt_irrefl 0) hp
    · rintro ⟨ha, hb⟩
      simp [act, ha, hb]
  rw [← mulVec_injective_iff_isUnit]
  constructor
  · intro h x y hxy
    have ha := congrArg Prod.fst hxy
    have hb := congrArg Prod.snd hxy
    change A *ᵥ x = A *ᵥ y at ha
    change Bᵀ *ᵥ x = Bᵀ *ᵥ y at hb
    apply h
    rw [act, act, ha, hb]
  · intro h x y hxy
    have hdiff : S *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    obtain ⟨ha, hb⟩ := (kernel (x - y)).mp hdiff
    apply sub_eq_zero.mp
    apply @h (x - y) 0
    simp [ha, hb]
