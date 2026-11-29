import Mathlib

/-!
# Does the difference of two converging infinite series induce zeta zeros?

Source: https://mathoverflow.net/questions/142629

The question asks whether the two alternating modifications of the zeta series
converge individually for Re(s) > 1 and whether their normalized difference is
2 η(s - 1) / (1 - s). It also asks about absolute convergence at 1 < Re(s) ≤ 2.

Formalization notes:
* Both partial sums start at index zero. In the first series the index of
  the original summand is n + 1, and in the second it is n.
* Ordinary convergence uses the limit of the ordered finite partial sums.
  Absolute convergence uses summability of the norms of the terms.
* The Dirichlet eta function is expressed by its zeta product with the
  removable value log(2) at 1. This keeps s = 2 in the stated half-plane.
* The normalization of the difference is exactly 1 / (2 (s - 1)), as in
  the question. The identity relates its zeros to those of the shifted
  zeta function and to the extra zeros from the eta factor.
-/

open Filter
open scoped Topology

namespace OMA.S_mo_142629

noncomputable def firstTerm (s : ℂ) (n : ℕ) : ℂ :=
  (s + (-1 : ℂ) ^ (n + 1) * (1 + 2 * ((n : ℂ) + 1))) / ((n : ℂ) + 1) ^ s

noncomputable def secondTerm (s : ℂ) (n : ℕ) : ℂ :=
  (s + (-1 : ℂ) ^ n * (1 + 2 * (n : ℂ))) / ((n : ℂ) + 1) ^ s

noncomputable def partialSum (a : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, a n

noncomputable def eta (w : ℂ) : ℂ :=
  if w = 1 then Complex.log 2 else (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w

theorem main : ∀ s : ℂ, 1 < s.re →
    (∃ A B : ℂ,
      Tendsto (partialSum (firstTerm s)) atTop (𝓝 A) ∧
      Tendsto (partialSum (secondTerm s)) atTop (𝓝 B) ∧
      (A - B) / (2 * (s - 1)) = 2 / (1 - s) * eta (s - 1)) ∧
    (Summable (fun n => ‖firstTerm s n‖) ↔ 2 < s.re) ∧
    (Summable (fun n => ‖secondTerm s n‖) ↔ 2 < s.re) := by
  sorry

end OMA.S_mo_142629
