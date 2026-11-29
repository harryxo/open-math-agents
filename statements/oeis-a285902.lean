import Mathlib

/-!
# OEIS A285902: even-length consecutive partitions and reflected subparts

Source: https://oeis.org/A285902

The sequence counts the partitions of positive integers up to n into an even number
of consecutive positive integers. Omar E. Pol conjectured that the same sequence
counts equidistant pairs of subparts in the symmetric representations of the
divisor sums of those integers.

Formalization notes

* A consecutive partition is specified by its positive first part a and length k.
  Its sum is j exactly when 2*j = k*(2*a+k-1). Both a and k are at most j.
* A249223 gives the width on the k-th leg of the left half as the number of
  divisors d of j satisfying k/2 < d <= k. The leg exists when k is positive
  and k*(k+1) <= 2*j, the row-length condition in A237593.
* Following A279387, a subpart is a run at one unit-width layer. At a transition
  from leg k-1 to leg k, a run ends at each level above the new width and at or
  below the old width. Such a run lies to the left of the diagonal and gives one
  pair with its reflection. Runs continuing through the diagonal do not give
  pairs. The starting width at leg 0 is zero.
* The two counts are summed over j from 1 to n, the published offset being 1.
-/

namespace OMA.S_oeis_a285902

/-- Width on leg k in the left half of the symmetric representation of sigma(j). -/
def width (j k : ℕ) : ℕ :=
  (j.divisors.filter fun d => d ≤ k ∧ k < 2 * d).card

/-- First parts of length-k consecutive partitions of j. -/
def starts (j k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 j).filter fun a => 2 * j = k * (2 * a + k - 1)

/-- Number of consecutive partitions of j with an even positive length. -/
def evenPartitions (j : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 j, if k % 2 = 0 then (starts j k).card else 0

/-- Number of pairs of distinct mirror subparts in the symmetric representation of sigma(j). -/
def mirrorPairs (j : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 j,
    if k * (k + 1) ≤ 2 * j then width j (k - 1) - width j k else 0

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∑ j ∈ Finset.Icc 1 n, evenPartitions j) =
      ∑ j ∈ Finset.Icc 1 n, mirrorPairs j := by
  sorry

end OMA.S_oeis_a285902
