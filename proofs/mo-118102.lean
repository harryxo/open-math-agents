import OMAStatements.S_mo_118102
import Mathlib

namespace OMA.P_mo_118102

open Subgroup
open scoped IsMulCommutative

theorem key_lemma {G : Type} [Group G] (C : Subgroup G) (hC : C ≤ Subgroup.center G) (g : G) :
    ∀ (k : ℕ) (g₀ : G), g₀⁻¹ * g ^ k * g₀ ∈ C → g₀⁻¹ * g ^ k * g₀ = g ^ k := by
  intro k g₀ hk
  have hz := Subgroup.mem_center_iff.mp (hC hk) g₀
  have h2 : g₀ * (g₀⁻¹ * g ^ k * g₀) = g ^ k * g₀ := by group
  rw [hz] at h2
  exact mul_right_cancel h2

theorem pow_mem' {G : Type} [Group G] (C : Subgroup G) (hC : C ≤ Subgroup.center G) (g : G) :
    g ^ C.index ∈ C :=
  MonoidHom.transfer_eq_pow_aux g (key_lemma C hC g)

theorem pow_mul' {G : Type} [Group G] (C : Subgroup G) (hC : C ≤ Subgroup.center G)
    (hi : C.index ≠ 0) (g h : G) :
    (g * h) ^ C.index = g ^ C.index * h ^ C.index := by
  have : C.FiniteIndex := ⟨hi⟩
  let ϕ : C →* Subgroup.center G := Subgroup.inclusion hC
  have e1 := MonoidHom.transfer_eq_pow ϕ (g * h) (key_lemma C hC (g * h))
  have e2 := MonoidHom.transfer_eq_pow ϕ g (key_lemma C hC g)
  have e3 := MonoidHom.transfer_eq_pow ϕ h (key_lemma C hC h)
  have hm := (MonoidHom.transfer ϕ).map_mul g h
  rw [e1, e2, e3] at hm
  have := congrArg (fun x : Subgroup.center G => (x : G)) hm
  simpa [ϕ] using this

end OMA.P_mo_118102

theorem OMA.solution : type_of% @OMA.S_mo_118102.main := by
  intro G _ C hC hi g h
  exact ⟨OMA.P_mo_118102.pow_mem' C hC g, OMA.P_mo_118102.pow_mul' C hC hi g h⟩
