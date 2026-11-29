import OMAStatements.S_oeis_a366032
import Mathlib

namespace OMA.P_oeis_a366032

open OMA.S_oeis_a366032

private lemma first_two_primes : primePrefix 2 = [2, 3] := by
  simp [primePrefix, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]

private lemma bottom_three (k : ℕ) : replacementBottom 3 k = bottom 2 [2, 3, k] :=
  congrArg (fun row => bottom 2 (row ++ [k])) first_two_primes

lemma least_replacement_three : IsLeast (replacements 3) 7 := by
  have hp : primeAt 2 = 3 := Nat.nth_prime_one_eq_three
  constructor
  · change primeAt 2 < 7 ∧ Odd 7 ∧ replacementBottom 3 7 ≠ 1
    refine ⟨by omega, ⟨3, by decide⟩, ?_⟩
    rw [bottom_three]
    decide
  · intro k hk
    change primeAt 2 < k ∧ Odd k ∧ replacementBottom 3 k ≠ 1 at hk
    by_contra! hlt
    obtain ⟨m, hm⟩ := hk.2.1
    have hk5 : k = 5 := by omega
    apply hk.2.2
    rw [hk5, bottom_three]
    decide

lemma zero_term_refutes (n : ℕ) (hn : 3 ≤ n) (h : IsTerm n 0) : ¬ GilbreathConjecture := by
  rintro hg
  obtain ⟨k, hleast, hzero⟩ := h
  have he : k = primeAt n := by omega
  have hk := hleast.1
  change primeAt (n - 1) < k ∧ Odd k ∧ replacementBottom n k ≠ 1 at hk
  exact hk.2.2 (he.symm ▸ hg n (by omega))

end OMA.P_oeis_a366032

theorem OMA.solution : type_of% @OMA.S_oeis_a366032.main := by
  refine ⟨OMA.P_oeis_a366032.zero_term_refutes, OMA.P_oeis_a366032.least_replacement_three,
    ⟨7, OMA.P_oeis_a366032.least_replacement_three, ?_⟩⟩
  have hp : OMA.S_oeis_a366032.primeAt 3 = 5 := Nat.nth_prime_two_eq_five
  rw [hp]
  decide
