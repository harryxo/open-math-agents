import OMAStatements.S_mo_117877
import Mathlib

namespace OMA.P_mo_117877

open OMA.S_mo_117877

theorem sSup_le_of_dom (A B : Set ℕ) (hB : BddAbove B)
    (h : ∀ k ∈ A, ∃ k' ∈ B, k ≤ k') : sSup A ≤ sSup B := by
  apply csSup_le'
  intro k hk
  obtain ⟨k', hk', hle⟩ := h k hk
  exact le_trans hle (le_csSup hB hk')

theorem bdd_nat (n : ℕ) :
    BddAbove {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ APFreeNat S ∧ S.card = k} := by
  refine ⟨n, ?_⟩
  rintro k ⟨S, hS, -, rfl⟩
  have := Finset.card_le_card hS
  simpa using this

theorem bdd_mod (m : ℕ) (hm : 1 ≤ m) :
    BddAbove {k : ℕ | ∃ S : Finset (ZMod m), APFreeMod m S ∧ S.card = k} := by
  haveI : NeZero m := ⟨by omega⟩
  refine ⟨m, ?_⟩
  rintro k ⟨S, -, rfl⟩
  have := Finset.card_le_univ S
  simpa using this

theorem part1 (n : ℕ) (hn : 1 ≤ n) : e3Mod n ≤ e3Nat n := by
  haveI : NeZero n := ⟨by omega⟩
  unfold e3Mod e3Nat
  apply sSup_le_of_dom _ _ (bdd_nat n)
  rintro k ⟨S, hS, rfl⟩
  let f : ZMod n → ℕ := fun x => x.val + 1
  have hf : Function.Injective f := by
    intro x y hxy
    have : x.val = y.val := by simpa [f] using hxy
    exact ZMod.val_injective n this
  refine ⟨(S.image f).card, ⟨S.image f, ?_, ?_, rfl⟩, ?_⟩
  · intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    have := ZMod.val_lt x
    simp only [Finset.mem_Icc, f]
    omega
  · intro a ha b hb c hc hab hac hbc habc
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hc
    have hab' : a ≠ b := fun h => hab (by rw [h])
    have hac' : a ≠ c := fun h => hac (by rw [h])
    have hbc' : b ≠ c := fun h => hbc (by rw [h])
    have h1 : a.val + b.val = 2 * c.val := by simp only [f] at habc; omega
    apply hS a haS b hbS c hcS hab' hac' hbc'
    have h2 : ((a.val + b.val : ℕ) : ZMod n) = ((2 * c.val : ℕ) : ZMod n) := by rw [h1]
    push_cast at h2
    simpa [ZMod.natCast_zmod_val] using h2
  · rw [Finset.card_image_of_injective _ hf]

theorem part2 (n : ℕ) (hn : 1 ≤ n) : e3Nat n ≤ e3Mod (2 * n) := by
  unfold e3Mod e3Nat
  apply sSup_le_of_dom _ _ (bdd_mod (2 * n) (by omega))
  rintro k ⟨S, hS, hAP, rfl⟩
  let g : ℕ → ZMod (2 * n) := fun x => (x : ZMod (2 * n))
  have hmem : ∀ x ∈ S, 1 ≤ x ∧ x ≤ n := fun x hx => Finset.mem_Icc.mp (hS hx)
  have hg : Set.InjOn g S := by
    intro x hx y hy hxy
    have hx' := hmem x hx
    have hy' := hmem y hy
    have h := (ZMod.natCast_eq_natCast_iff' x y (2 * n)).mp hxy
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  refine ⟨(S.image g).card, ⟨S.image g, ?_, rfl⟩, ?_⟩
  · intro a ha b hb c hc hab hac hbc habc
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hc
    have hab' : a ≠ b := fun h => hab (by rw [h])
    have hac' : a ≠ c := fun h => hac (by rw [h])
    have hbc' : b ≠ c := fun h => hbc (by rw [h])
    have ha' := hmem a haS
    have hb' := hmem b hbS
    have hc' := hmem c hcS
    have h2 : ((a + b : ℕ) : ZMod (2 * n)) = ((2 * c : ℕ) : ZMod (2 * n)) := by
      push_cast
      exact habc
    have h3 := (ZMod.natCast_eq_natCast_iff' (a + b) (2 * c) (2 * n)).mp h2
    rw [Nat.mod_eq_of_lt (by omega)] at h3
    rcases Nat.lt_or_ge c n with hcn | hcn
    · rw [Nat.mod_eq_of_lt (by omega)] at h3
      exact hAP a haS b hbS c hcS hab' hac' hbc' h3
    · have hc2 : c = n := by omega
      rw [hc2, Nat.mod_self] at h3
      omega
  · rw [Finset.card_image_of_injOn hg]

end OMA.P_mo_117877

theorem OMA.solution : type_of% @OMA.S_mo_117877.main := by
  intro n hn
  exact ⟨OMA.P_mo_117877.part1 n hn, OMA.P_mo_117877.part2 n hn⟩
