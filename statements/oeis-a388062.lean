import Mathlib

/-!
# OEIS A388062: the first failure after a greedy prime offset pattern

Source: https://oeis.org/A388062

The entry says that if the first Hardy–Littlewood conjecture, or the prime k-tuple
conjecture, holds, then a(n) is nonzero for every n. Here a(n) is the least prime p
for which the first n offsets of A135311 give primes p + offset but the next
offset does not, with a(n) set to zero if there is no such p.

Formalization notes:
* A135311 starts at zero and repeatedly adjoins the least larger integer that
  preserves admissibility. A finite set is admissible if it omits a residue
  class modulo every prime, as in https://oeis.org/A135311.
* `offsets n` contains A135311(1) through A135311(n + 1), where A135311(1) = 0.
  Primality at the zero offset expresses the requirement that p itself is prime.
* The hypothesis is the qualitative prime k-tuple conjecture: arbitrarily
  large translates of any admissible finite set consist of primes.
* The conclusion asserts that the candidate set defining a(n + 1) is nonempty.
  Its least element is then positive because it is prime.
* A finite admissibility test in Lean reproduces A135311(1) through A135311(25)
  and the minima at A388062(1) through A388062(7) and A388062(24).
-/

namespace OMA.S_oeis_a388062

/-- Every prime modulus omits at least one residue among the offsets. -/
def Admissible (s : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ r < q, ∀ x ∈ s, x % q ≠ r

/-- The next greedy offset after the finite prefix. -/
noncomputable def nextOffset (s : Finset ℕ) : ℕ :=
  sInf {t : ℕ | (∀ x ∈ s, x < t) ∧ Admissible (insert t s)}

/-- The first n + 1 offsets of A135311. -/
noncomputable def offsets : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => insert (nextOffset (offsets n)) (offsets n)

/-- The qualitative prime k-tuple conjecture. -/
def PrimeTuples : Prop :=
  ∀ s : Finset ℕ, Admissible s →
    ∀ B : ℕ, ∃ p > B, ∀ x ∈ s, (p + x).Prime

theorem main : PrimeTuples → ∀ n : ℕ, ∃ p : ℕ,
    (∀ x ∈ offsets n, (p + x).Prime) ∧ ¬ (p + nextOffset (offsets n)).Prime := by
  sorry

end OMA.S_oeis_a388062
