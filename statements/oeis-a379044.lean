import Mathlib

/-!
# A379044: Powers of two at the end of a full decreasing cycle

Source: https://oeis.org/A379044
Credit: @harryxo

The conjecture says that full cycles of decrementing greatest prime factors end at
a term that is a power of two. The entry describes a full cycle as one that starts
at a prime above 2 and descends through the preceding primes until it reaches 2.
For example, the terms at indices 13 through 16 are 14, 60, 24, 16, whose greatest
prime factors are 7, 5, 3, 2.

Formalization notes
* The sequence starts at index 1 with terms 1 and 2. Each later term is the
  least unused positive integer whose least prime nondivisor is the greatest
  prime factor of the previous term.
* A cycle is indexed by its terms. Its greatest prime factors are the primes
  with zero-based indices `steps, steps - 1, …, 0`, in that order. The final
  term of the cycle is the term before the greedy rule selects the next odd term.
* A positive exponent expresses that the terminal term is a power of two
  greater than one.
-/

namespace OMA.S_oeis_a379044

/-- The largest prime divisor, with value zero when there are no prime factors. -/
def greatestPrimeFactor (m : ℕ) : ℕ := m.primeFactors.sup id

/-- The least prime that fails to divide `m` is `p`. -/
def HasLeastPrimeNondivisor (m p : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ m ∧ ∀ q < p, q.Prime → q ∣ m

/-- The first `n + 2` terms, most recent first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | n + 1 =>
    let previous := terms n
    let p := greatestPrimeFactor (previous.headD 0)
    sInf {m : ℕ | 0 < m ∧ m ∉ previous ∧ HasLeastPrimeNondivisor m p} :: previous

/-- A379044 at its one-based index. The value at zero is unused. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => (terms n).headD 0

/-- A full cycle descends through consecutive primes from a prime above two to two. -/
def IsFullDecreasingCycle (start steps : ℕ) : Prop :=
  0 < steps ∧ ∀ j ≤ steps, greatestPrimeFactor (a (start + j)) = Nat.nth Nat.Prime (steps - j)

theorem main : ∀ start steps : ℕ, 1 ≤ start → IsFullDecreasingCycle start steps →
    ∃ e : ℕ, 0 < e ∧ a (start + steps) = 2 ^ e := by
  sorry

end OMA.S_oeis_a379044
