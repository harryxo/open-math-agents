import OMAStatements.S_mo_219608
import Mathlib

namespace OMA.P_mo_219608

open Module Submodule
open scoped Classical

variable {K : Type*} [Field K]

/-- The standard basis vectors plus the all-ones vector. -/
noncomputable def V (ℓ : ℕ) : Finset (Fin ℓ → K) :=
  insert (fun _ => 1) (Finset.univ.image (fun i : Fin ℓ => Pi.single i (1 : K)))

theorem single_inj (ℓ : ℕ) : Function.Injective (fun i : Fin ℓ => Pi.single i (1 : K)) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [Pi.single_apply, hij] at this

theorem ones_ne_single (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (i : Fin ℓ) :
    (fun _ : Fin ℓ => (1 : K)) ≠ Pi.single i (1 : K) := by
  intro h
  obtain ⟨j, hj⟩ : ∃ j : Fin ℓ, j ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
  have := congrFun h j
  simp [Pi.single_apply, hj] at this

theorem card_V (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : (V (K := K) ℓ).card = ℓ + 1 := by
  unfold V
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (single_inj ℓ)]
  · simp
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i h
    exact ones_ne_single ℓ hℓ i h.symm

theorem two_missing (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (S : Finset (Fin ℓ → K)) (hS : S ⊆ V ℓ)
    (hc : S.card = ℓ) (u w : Fin ℓ → K) (hu : u ∈ V ℓ) (hw : w ∈ V ℓ) (huw : u ≠ w) :
    u ∈ S ∨ w ∈ S := by
  by_contra h
  push_neg at h
  have h1 : S ⊆ ((V ℓ).erase u).erase w := by
    intro x hx
    simp only [Finset.mem_erase]
    exact ⟨fun e => h.2 (e ▸ hx), fun e => h.1 (e ▸ hx), hS hx⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (by simp [Finset.mem_erase]; exact ⟨huw.symm, hw⟩),
    Finset.card_erase_of_mem hu, card_V ℓ hℓ] at h2
  omega

theorem single_mem_span (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (S : Finset (Fin ℓ → K)) (hS : S ⊆ V ℓ)
    (hc : S.card = ℓ) (j : Fin ℓ) : Pi.single j (1 : K) ∈ span K (S : Set (Fin ℓ → K)) := by
  have hmem : ∀ i, Pi.single i (1 : K) ∈ V ℓ := fun i => by
    unfold V; simp
  have hones : (fun _ : Fin ℓ => (1 : K)) ∈ V ℓ := by unfold V; simp
  by_cases hj : Pi.single j (1 : K) ∈ S
  · exact subset_span hj
  · have ho : (fun _ : Fin ℓ => (1 : K)) ∈ S :=
      ((two_missing ℓ hℓ S hS hc _ _ (hmem j) hones (ones_ne_single ℓ hℓ j).symm).resolve_left hj)
    have hi : ∀ i, i ≠ j → Pi.single i (1 : K) ∈ S := fun i hij =>
      (two_missing ℓ hℓ S hS hc _ _ (hmem j) (hmem i)
        (fun e => hij ((single_inj ℓ e).symm))).resolve_left hj
    have hsum : (fun _ : Fin ℓ => (1 : K)) = ∑ i, Pi.single i (1 : K) := by
      exact (Finset.univ_sum_single (fun _ : Fin ℓ => (1 : K))).symm
    have heq : Pi.single j (1 : K) =
        (fun _ : Fin ℓ => (1 : K)) - ∑ i ∈ Finset.univ.erase j, Pi.single i (1 : K) := by
      rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      abel
    rw [heq]
    refine sub_mem (subset_span ho) (sum_mem fun i hi' => subset_span (hi i ?_))
    exact (Finset.mem_erase.mp hi').1

theorem key (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ∃ V : Finset (Fin ℓ → K), ℓ < V.card ∧
      ∀ S : Finset (Fin ℓ → K), S ⊆ V → S.card = ℓ →
        LinearIndependent K (fun v : S => (v : Fin ℓ → K)) := by
  refine ⟨V ℓ, by rw [card_V ℓ hℓ]; omega, fun S hS hc => ?_⟩
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [Subtype.range_coe_subtype]
    have : (⊤ : Submodule K (Fin ℓ → K)) = span K (Set.range (Pi.basisFun K (Fin ℓ))) :=
      (Pi.basisFun K (Fin ℓ)).span_eq.symm
    rw [this]
    refine span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    simpa [Pi.basisFun_apply] using single_mem_span ℓ hℓ S hS hc j
  · simp [hc]

end OMA.P_mo_219608

theorem OMA.solution : type_of% @OMA.S_mo_219608.main := by
  intro σ ℓ _ hℓ
  exact OMA.P_mo_219608.key ℓ hℓ
