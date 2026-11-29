import Mathlib

/-!
# OEIS A335081: the isospectral chain conjecture

Source: https://oeis.org/A335081
Credit: @harryxo

Isospectral Chain Conjecture: There exist isospectral chains of any positive length.

Formalization notes:
* For each distinct prime divisor p of a chain entry N, its spectral basis contains the
  unique natural representative below N that is 1 modulo the full power of p dividing N
  and 0 modulo the full power of each other prime dividing N. This is the representative
  defined in Ianakiev, Power-spectral Numbers, Definition 1 and equation (5).
* The source defines the index for numbers with at least two distinct prime divisors.
  An entry has index k when its spectral basis sums to k * N + 1.
* All entries share the same finite set of spectral representatives. For first entry N,
  the kth entry is N / k, with k dividing N. This encodes the source equalities
  N₁ = 2 * N₂ = ... = n * Nₙ. The conjecture asks for a chain of every positive length.
-/

namespace OMA.S_oeis_a335081

/-- The least representatives of the prime-power coordinate idempotents of N. -/
def HasSpectralBasis (N : ℕ) (S : Finset ℕ) : Prop :=
  1 < N.primeFactors.card ∧
    ∃ e : ℕ → ℕ, S = N.primeFactors.image e ∧
      ∀ p ∈ N.primeFactors, e p < N ∧
        ∀ q ∈ N.primeFactors,
          e p ≡ (if p = q then 1 else 0) [MOD q ^ N.factorization q]

theorem main : ∀ n : ℕ, 0 < n → ∃ (N : ℕ) (S : Finset ℕ),
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      k ∣ N ∧ HasSpectralBasis (N / k) S ∧ S.sum id = k * (N / k) + 1 := by
  sorry

end OMA.S_oeis_a335081
