import OMAStatements.S_oeis_a397258
import Mathlib

namespace OMA.P_oeis_a397258

open OMA.S_oeis_a397258

private theorem next_spec (r : ℕ) : 1 < next r ∧ (r + next r).Prime := by
  let candidates : Set ℕ := {p | p.Prime ∧ r + 1 < p}
  obtain ⟨p, hp, hp_prime⟩ := Nat.exists_infinite_primes (r + 2)
  have hmem : sInf candidates ∈ candidates := Nat.sInf_mem ⟨p, hp_prime, by omega⟩
  obtain ⟨hprime, habove⟩ : (sInf candidates).Prime ∧ r + 1 < sInf candidates := hmem
  change 1 < sInf candidates - r ∧ (r + (sInf candidates - r)).Prime
  have heq : r + (sInf candidates - r) = sInf candidates := by omega
  refine ⟨by omega, ?_⟩
  rw [heq]
  exact hprime

private theorem history_prod_pos (j : ℕ) : 0 < (history j).prod := by
  induction j with
  | zero => simp [history]
  | succ j ih =>
      rw [history, List.prod_cons]
      exact Nat.mul_pos (Nat.zero_lt_of_lt (next_spec (history j).prod).1) ih

private theorem mem_history {m j : ℕ} (hm : 0 < m) (hle : m ≤ j + 1) :
    B m ∈ history j := by
  induction j with
  | zero =>
      have : m = 1 := by omega
      subst m
      simp [B, history]
  | succ j ih =>
      by_cases hlast : m = j + 1 + 1
      · subst m
        simp [B, history]
      · rw [history, List.mem_cons]
        exact Or.inr (ih (by omega))

private theorem term_ne_of_lt {m k : ℕ} (hm : 0 < m) (hlt : m < k) : B m ≠ B k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  cases i with
  | zero => omega
  | succ j =>
      have hmem : B m ∈ history j := mem_history hm (by omega)
      have hr := history_prod_pos j
      change B m ≠ next (history j).prod
      intro heq
      have hd : next (history j).prod ∣ (history j).prod := heq ▸ List.dvd_prod hmem
      obtain ⟨hgt, hp⟩ := next_spec (history j).prod
      have hd' : next (history j).prod ∣ (history j).prod + next (history j).prod :=
        dvd_add hd (dvd_refl _)
      rcases (Nat.dvd_prime hp).1 hd' with h_one | h_all <;> omega

end OMA.P_oeis_a397258

open OMA.P_oeis_a397258 in
open OMA.S_oeis_a397258 in
theorem OMA.solution : type_of% @OMA.S_oeis_a397258.main := by
  intro hprimes m hm
  constructor
  · intro hlate k hk
    by_contra! hlt
    have hprime : (B k).Prime := (hprimes (B k)).mpr ⟨k, by omega, rfl⟩
    obtain ⟨j, hj, hjm, heq⟩ := hlate (B k) hprime hlt
    exact term_ne_of_lt hj (hjm.trans hk) heq
  · intro hmin p hp hlt
    obtain ⟨k, hk, heq⟩ := (hprimes p).mp hp
    refine ⟨k, hk, ?_, heq⟩
    by_contra! hge
    rcases eq_or_lt_of_le hge with h_eq | h_gt
    · subst k
      omega
    · have hle := hmin k h_gt
      omega
