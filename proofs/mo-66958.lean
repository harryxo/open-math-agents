import OMAStatements.S_mo_66958
import Mathlib

namespace OMA.P_mo_66958

open scoped MatrixGroups

private def upper (N : ℕ) : SL(2, ℤ) :=
  ⟨!![1, (N : ℤ); 0, 1], by simp⟩

private def lower (N : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (N : ℤ), 1], by simp⟩

private theorem upper_mem (N : ℕ) : upper N ∈ CongruenceSubgroup.Gamma N := by
  rw [CongruenceSubgroup.Gamma_mem]
  change ((1 : ℤ) : ZMod N) = 1 ∧ ((N : ℤ) : ZMod N) = 0 ∧
    ((0 : ℤ) : ZMod N) = 0 ∧ ((1 : ℤ) : ZMod N) = 1
  simp [ZMod.natCast_self]

private theorem lower_mem (N : ℕ) : lower N ∈ CongruenceSubgroup.Gamma N := by
  rw [CongruenceSubgroup.Gamma_mem]
  change ((1 : ℤ) : ZMod N) = 1 ∧ ((0 : ℤ) : ZMod N) = 0 ∧
    ((N : ℤ) : ZMod N) = 0 ∧ ((1 : ℤ) : ZMod N) = 1
  simp [ZMod.natCast_self]

private theorem upper_sub (N : ℕ) (v : Fin 2 → ℚ) :
    ((upper N).val.map (Int.castRingHom ℚ)).mulVec v - v =
      ((N : ℚ) * v 1) • Pi.single (0 : Fin 2) (1 : ℚ) := by
  funext i
  fin_cases i <;> simp [upper]

private theorem lower_sub (N : ℕ) (v : Fin 2 → ℚ) :
    ((lower N).val.map (Int.castRingHom ℚ)).mulVec v - v =
      ((N : ℚ) * v 0) • Pi.single (1 : Fin 2) (1 : ℚ) := by
  funext i
  fin_cases i <;> simp [lower]

private theorem invariant_eq_bot_or_top (N : ℕ) (hN : 3 ≤ N)
    (W : Submodule ℚ (Fin 2 → ℚ))
    (hStable : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma N →
      ∀ v ∈ W, (γ.val.map (Int.castRingHom ℚ)).mulVec v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  have hNQ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have cancelScalar {c : ℚ} {v : Fin 2 → ℚ} (hc : c ≠ 0) (h : c • v ∈ W) : v ∈ W := by
    have h' := W.smul_mem c⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h'
  have firstOfSecond {v : Fin 2 → ℚ} (hv : v ∈ W) (hv1 : v 1 ≠ 0) :
      Pi.single (0 : Fin 2) (1 : ℚ) ∈ W := by
    have h := W.sub_mem (hStable _ (upper_mem N) v hv) hv
    rw [upper_sub] at h
    exact cancelScalar (mul_ne_zero hNQ hv1) h
  have secondOfFirst {v : Fin 2 → ℚ} (hv : v ∈ W) (hv0 : v 0 ≠ 0) :
      Pi.single (1 : Fin 2) (1 : ℚ) ∈ W := by
    have h := W.sub_mem (hStable _ (lower_mem N) v hv) hv
    rw [lower_sub] at h
    exact cancelScalar (mul_ne_zero hNQ hv0) h
  obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hBasis : Pi.single (0 : Fin 2) (1 : ℚ) ∈ W ∧ Pi.single (1 : Fin 2) (1 : ℚ) ∈ W := by
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        intro h
        apply hvne
        funext i
        fin_cases i
        · exact h
        · exact hv1
      have he1 := secondOfFirst hv hv0
      exact ⟨firstOfSecond he1 (by simp), he1⟩
    · have he0 := firstOfSecond hv hv1
      exact ⟨he0, secondOfFirst he0 (by simp)⟩
  right
  apply top_unique
  intro u _
  have hu : u = u 0 • Pi.single (0 : Fin 2) (1 : ℚ) + u 1 • Pi.single (1 : Fin 2) (1 : ℚ) := by
    funext i
    fin_cases i <;> simp
  rw [hu]
  exact W.add_mem (W.smul_mem _ hBasis.1) (W.smul_mem _ hBasis.2)

end OMA.P_mo_66958

theorem OMA.solution : type_of% @OMA.S_mo_66958.main := by
  exact OMA.P_mo_66958.invariant_eq_bot_or_top
