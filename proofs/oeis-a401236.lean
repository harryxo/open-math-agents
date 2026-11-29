import OMAStatements.S_oeis_a401236
import Mathlib

namespace OMA.P_oeis_a401236

open OMA.S_oeis_a401236

private lemma primeAt_prime (i : ℕ) : (primeAt i).Prime :=
  Nat.prime_nth_prime i

private lemma primeWeight_succ (i : ℕ) : primeWeight (i + 1) = primeWeight i * primeAt i :=
  Finset.prod_range_succ primeAt i

private lemma lt_primeWeight (i : ℕ) : i < primeWeight i := by
  induction i with
  | zero => simp [primeWeight]
  | succ i ih =>
    rw [primeWeight_succ]
    calc
      i + 1 < primeWeight i * 2 := by omega
      _ ≤ primeWeight i * primeAt i := Nat.mul_le_mul_left _ (primeAt_prime i).two_le

private lemma primorialLog_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primorialLog (a * b) = primorialLog a + primorialLog b := by
  unfold primorialLog
  simpa only [List.map_append, List.sum_append] using
    ((Nat.perm_primeFactorsList_mul ha hb).map (fun p => primeWeight (Nat.count Nat.Prime p))).sum_eq

private lemma primorialLog_pow (i e : ℕ) : primorialLog (primeAt i ^ e) = e * primeWeight i := by
  have hi : Nat.count Nat.Prime (primeAt i) = i :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
  simp [primorialLog, (primeAt_prime i).primeFactorsList_pow, hi]

private lemma primorialLog_product (m k : ℕ) :
    primorialLog (∏ i ∈ Finset.range k, primeAt i ^ primeDigit m i) =
      ∑ i ∈ Finset.range k, primeDigit m i * primeWeight i := by
  induction k with
  | zero => simp [primorialLog]
  | succ k ih =>
    have hprefix : (∏ i ∈ Finset.range k, primeAt i ^ primeDigit m i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (primeAt_prime i).ne_zero
    have hlast : primeAt k ^ primeDigit m k ≠ 0 := pow_ne_zero _ (primeAt_prime k).ne_zero
    rw [Finset.prod_range_succ, Finset.sum_range_succ,
      primorialLog_mul hprefix hlast, ih, primorialLog_pow]

private lemma digits_reconstruct (m k : ℕ) :
    (∑ i ∈ Finset.range k, primeDigit m i * primeWeight i) + (m / primeWeight k) * primeWeight k =
      m := by
  induction k with
  | zero => simp [primeWeight]
  | succ k ih =>
    rw [Finset.sum_range_succ, primeWeight_succ, ← Nat.div_div_eq_div_mul, primeDigit]
    calc
      _ = (∑ i ∈ Finset.range k, primeDigit m i * primeWeight i) +
          ((m / primeWeight k) % primeAt k + primeAt k * (m / primeWeight k / primeAt k)) *
            primeWeight k := by ring
      _ = m := by rw [Nat.mod_add_div, ih]

lemma primorialLog_exp (m : ℕ) : primorialLog (primorialExp m) = m := by
  rw [primorialExp, primorialLog_product]
  simpa only [Nat.div_eq_of_lt (lt_primeWeight m), zero_mul, add_zero] using digits_reconstruct m m

end OMA.P_oeis_a401236

theorem OMA.solution : type_of% @OMA.S_oeis_a401236.main := by
  intro n
  rw [OMA.S_oeis_a401236.a, OMA.P_oeis_a401236.primorialLog_exp]
  exact (Nat.find_spec (Nat.exists_infinite_primes (OMA.S_oeis_a401236.primeWeight n + 2))).2
