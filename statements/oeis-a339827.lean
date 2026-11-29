import Mathlib

/-!
# OEIS A339827: first occurrences of prefixes of the odd Fibonacci-word bisection

Source: https://oeis.org/A339827

The entry conjectures that the first-occurrence sequence has infinitely many
distinct values. It also states that every finite block of A339824 then occurs
infinitely often in A339825.

Formalization notes:
* The Fibonacci word is indexed from zero using the entry's floor formula.
  A339824 takes positions 2*j, and A339825 takes positions 2*j + 1.
* The first-occurrence sequence searches A339824 for the prefix of A339825,
  with one-based search positions. The labels in the title are interchanged.
  The direction here agrees with the first worked example and all 67 listed
  terms, checked by evaluating the golden-ratio floors with integer square roots.
* The theorem asserts that each positive-length prefix has a match, that its
  least match positions take infinitely many values, and that every finite
  block of A339824 occurs arbitrarily far along A339825.
-/

namespace OMA.S_oeis_a339827

/-- The Fibonacci word A003849, indexed from zero. -/
noncomputable def word (j : ℕ) : ℤ :=
  2 - ⌊((j : ℝ) + 2) * Real.goldenRatio⌋ + ⌊((j : ℝ) + 1) * Real.goldenRatio⌋

/-- Length-n blocks sampled every two bits from positions u and v. -/
def BlockEq (u v n : ℕ) : Prop :=
  ∀ i < n, word (u + 2 * i) = word (v + 2 * i)

/-- The least one-based position of the odd prefix in the even bisection. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ BlockEq 1 (2 * (k - 1)) n}

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ BlockEq 1 (2 * (k - 1)) n) ∧
    (Set.range (fun n : ℕ => a (n + 1))).Infinite ∧
    (∀ s n K : ℕ, ∃ k > K, BlockEq (2 * s) (2 * k + 1) n) := by
  sorry

end OMA.S_oeis_a339827
