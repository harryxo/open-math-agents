import Mathlib

/-!
# Signless Stirling Numbers of 1st Kind and Probabilistic Descent

Source: https://mathoverflow.net/questions/133449

The question (MathOverflow 133449, by Aeryk) compares two situations.

Situation 1: the signless Stirling numbers of the first kind, where `s(n,k)` counts the
permutations of `n` elements made of exactly `k` cycles.

Situation 2: starting at `n`, choose a random integer in `0` to `n-1` (uniformly). If you pick
`0`, stop and say the process took 1 step. Otherwise repeat, counting the number of steps until
`0`. Let `P(n,k)` be the probability of starting at `n` and taking `k` steps to reach `0`.

The question asserts that a recursive computation gives `P(n,k) = s(n,k) / n!` and asks for the
reason behind this equality (the worked example is `P(4,2) = 11/24 = s(4,2)/4!`).

`main` states this equality for every starting point `n ≥ 1` and every number of steps `k`.
A disproof would exhibit `n ≥ 1` and `k` with `P(n,k) ≠ s(n,k)/n!`.

## Formalization notes

* `s(n,k)` is Mathlib's `Nat.stirlingFirst n k`, documented as the unsigned Stirling number of
  the first kind, the number of permutations of `n` elements with exactly `k` disjoint cycles.
* `P n k` is the probability that the process started at `n` reaches `0` after exactly `k`
  steps, defined by first-step analysis of the Markov chain: from `n + 1` the first step goes to
  each `m` in `0, ..., n` with probability `1/(n+1)`, and then exactly `k` further steps are
  needed from `m` (from `0` the process has stopped, so it needs `0` further steps with
  probability `1`). Thus `P 0 0 = 1`, `P 0 (k+1) = 0`, `P (n+1) 0 = 0` and
  `P (n+1) (k+1) = (∑_{m=0}^{n} P m k) / (n+1)`. Picking `0` directly contributes the
  1-step outcome, as in the question.
* The value `P 0 0 = 1` is only the absorbing base case of the recursion; the statement itself
  quantifies over starting points `n ≥ 1` as in the question, and over all `k : ℕ`.
* Probabilities are exact rationals (`ℚ`); `n!` is `Nat.factorial n` cast to `ℚ`.
-/

namespace OMA.S_mo_133449

/-- `P n k`: probability that the random descent started at `n` reaches `0` in exactly `k`
steps, by first-step analysis. -/
def P : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (∑ m ∈ Finset.range (n + 1), P m k) / (n + 1)

theorem main : ∀ n k : ℕ, 1 ≤ n →
    P n k = (Nat.stirlingFirst n k : ℚ) / (Nat.factorial n : ℚ) := by
  sorry

end OMA.S_mo_133449
