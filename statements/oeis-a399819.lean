import Mathlib

/-!
# A399819: A later prime cluster of at least 31 terms under Hardy–Littlewood

Source: https://oeis.org/A399819

A399819 counts the primes in each maximal cluster of consecutive prime gaps at most 8.
Its first cluster runs from 2 to 113 and has 30 primes. The entry states that the
Hardy–Littlewood prime-tuples conjecture predicts a later cluster with at least 31 primes.

Formalization notes

* An admissible finite set of offsets omits a residue class modulo each prime.
  The prime-tuples hypothesis supplies arbitrarily large translates consisting of primes.
* With prime endpoints `l` and `u`, the gap condition says that for every integer
  `m` from `l` through `u-1` there is a prime in `(m, m+8]`. This is equivalent to
  consecutive prime gaps at most 8 within the interval.
* Maximality is by inclusion among intervals with prime endpoints and the gap condition.
  A later cluster begins after 113, the end of the first cluster.
-/

namespace OMA.S_oeis_a399819

/-- The offsets omit a residue class modulo every prime. -/
def Admissible (offsets : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r < p, ∀ d ∈ offsets, d % p ≠ r

/-- The existence part of the Hardy–Littlewood prime-tuples conjecture. -/
def PrimeTuples : Prop :=
  ∀ offsets : Finset ℕ, Admissible offsets →
    ∀ bound : ℕ, ∃ t ≥ bound, ∀ d ∈ offsets, (t + d).Prime

/-- An interval of primes whose consecutive gaps are at most 8. -/
def Connected (l u : ℕ) : Prop :=
  l.Prime ∧ u.Prime ∧ l ≤ u ∧
    ∀ m : ℕ, l ≤ m → m < u → ∃ p : ℕ, p.Prime ∧ m < p ∧ p ≤ m + 8

/-- Maximality among intervals satisfying the gap condition. -/
def MaximalCluster (l u : ℕ) : Prop :=
  Connected l u ∧
    ∀ l' u' : ℕ, Connected l' u' → l' ≤ l → u ≤ u' → l' = l ∧ u' = u

theorem main :
    PrimeTuples →
    ∃ l u : ℕ, 113 < l ∧ MaximalCluster l u ∧
      31 ≤ ((Finset.Icc l u).filter Nat.Prime).card := by
  sorry

end OMA.S_oeis_a399819
