import OMAStatements.S_mo_364413
import Mathlib

namespace OMA.P_mo_364413

lemma key (N q d : ℕ) (hd : 0 < d) (h1 : q ^ d % N = 1 % N)
    (h2 : ∀ b, 0 < b → q ^ b % N = 1 % N → d ≤ b) :
    IsLeast {k : ℕ | 0 < k ∧ q ^ k ≡ 1 [MOD N]} d :=
  ⟨⟨hd, h1⟩, fun b hb => h2 b hb.1 hb.2⟩

lemma small (N q d : ℕ) (h2 : ∀ b < d, 0 < b → q ^ b % N ≠ 1 % N) :
    ∀ b, 0 < b → q ^ b % N = 1 % N → d ≤ b := by
  intro b hb hb1
  by_contra hlt
  exact h2 b (by omega) hb hb1

lemma ord_dvd (a n d k : ℕ) (hn : 1 < n) (hd : 0 < d) (hpow : a ^ d % n = 1)
    (hmin : ∀ r < d, 0 < r → a ^ r % n ≠ 1) (hk : a ^ k % n = 1) : d ∣ k := by
  have hk' : a ^ (k % d) % n = 1 := by
    have e : a ^ k = (a ^ d) ^ (k / d) * a ^ (k % d) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [e, Nat.mul_mod, Nat.pow_mod, hpow, one_pow, Nat.one_mod_eq_one.mpr (by omega), one_mul,
      Nat.mod_mod] at hk
    exact hk
  by_contra hnd
  exact hmin (k % d) (Nat.mod_lt _ hd)
    (Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))) hk'

lemma big : ∀ b, 0 < b → 29 ^ b % 223092870 = 1 % 223092870 → 7920 ≤ b := by
  intro b hb h
  have h' : 29 ^ b % 223092870 = 1 := h
  have m17 : 29 ^ b % 17 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (by norm_num : 17 ∣ 223092870), h']
  have m19 : 29 ^ b % 19 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (by norm_num : 19 ∣ 223092870), h']
  have m23 : 29 ^ b % 23 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (by norm_num : 23 ∣ 223092870), h']
  have m11 : 29 ^ b % 11 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (by norm_num : 11 ∣ 223092870), h']
  have d16 := ord_dvd 29 17 16 b (by norm_num) (by norm_num) (by norm_num) (by decide) m17
  have d18 := ord_dvd 29 19 18 b (by norm_num) (by norm_num) (by norm_num) (by decide) m19
  have d11 := ord_dvd 29 23 11 b (by norm_num) (by norm_num) (by norm_num) (by decide) m23
  have d10 := ord_dvd 29 11 10 b (by norm_num) (by norm_num) (by norm_num) (by decide) m11
  omega

end OMA.P_mo_364413

open OMA.P_mo_364413 in
theorem OMA.solution : type_of% @OMA.S_mo_364413.main := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro p h1 h2; omega
    · rw [show primorial 2 = 2 by decide +kernel]
      exact key _ _ _ (by norm_num) (by decide) (small _ _ _ (by decide))
  · refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro p h1 h2; interval_cases p; norm_num
    · rw [show primorial 3 = 6 by decide +kernel]
      exact key _ _ _ (by norm_num) (by decide) (small _ _ _ (by decide))
  · refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro p h1 h2; interval_cases p; norm_num
    · rw [show primorial 5 = 30 by decide +kernel]
      exact key _ _ _ (by norm_num) (by decide) (small _ _ _ (by decide))
  · refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro p h1 h2; interval_cases p <;> norm_num
    · rw [show primorial 7 = 210 by decide +kernel]
      exact key _ _ _ (by norm_num) (by decide) (small _ _ _ (by decide +kernel))
  · refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro p h1 h2; interval_cases p; norm_num
    · rw [show primorial 11 = 2310 by decide +kernel]
      exact key _ _ _ (by norm_num) (by decide +kernel) (small _ _ _ (by decide +kernel))
  · refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro p h1 h2; interval_cases p <;> norm_num
    · rw [show primorial 13 = 30030 by decide +kernel]
      exact key _ _ _ (by norm_num) (by decide +kernel) (small _ _ _ (by decide +kernel))
  · refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro p h1 h2; interval_cases p; norm_num
    · rw [show primorial 17 = 510510 by decide +kernel]
      exact key _ _ _ (by norm_num) (by decide +kernel) (small _ _ _ (by decide +kernel))
  · refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro p h1 h2; interval_cases p <;> norm_num
    · rw [show primorial 19 = 9699690 by decide +kernel]
      exact key _ _ _ (by norm_num) (by decide +kernel) (small _ _ _ (by decide +kernel))
  · refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro p h1 h2; interval_cases p <;> norm_num
    · rw [show primorial 23 = 223092870 by decide +kernel]
      exact key _ _ _ (by norm_num) (by decide +kernel) big
