import Mathlib

/-!
# Binomial probability distribution inequality

Source: https://mathoverflow.net/questions/489209
Credit: @harryxo

For positive integers `k > l`, let `n = k + l`. The success probability `p` satisfies
`p² / (1-p)² = k Pr(Bin(n,p) ≤ k) / (l Pr(Bin(n,p) ≥ k))`.
Show that `Pr(Bin(n-1,p) ≤ k-1) ≥ p`.

Formalization notes:
* `cdf n p t` is the finite sum of the binomial masses at `0, ..., t`.
* At least `k` successes among `k + l` draws means at most `l` failures, giving
  the inclusive upper tail as `cdf (k+l) (1-p) l`.
* The displayed equation is defined only for `0 < p < 1`: at `p = 0` the upper
  tail vanishes, and at `p = 1` the left denominator vanishes. In the open interval
  both denominators are positive.
* `main` states the inequality for every success probability satisfying the equation.
  A disproof would give positive integers and an interior probability satisfying the
  equation but violating the inequality.
-/

namespace OMA.S_mo_489209

noncomputable def cdf (n : ℕ) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

theorem main :
    ∀ (k l : ℕ), 0 < l → l < k → ∀ p : ℝ, 0 < p → p < 1 →
      p ^ 2 / (1 - p) ^ 2 =
        (k : ℝ) * cdf (k + l) p k / ((l : ℝ) * cdf (k + l) (1 - p) l) →
      p ≤ cdf (k + l - 1) p (k - 1) := by
  sorry

end OMA.S_mo_489209
