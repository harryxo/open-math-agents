import Mathlib

/-!
# A350542: Minimum span of four successive twin-prime pairs

Source: https://oeis.org/A350542
Credit: @harryxo

The source states that if the first twin-prime pair has average greater than
6, the least possible span of four successive pairs is 30.

Formalization notes

* The center of a twin-prime pair is its average. At center x the two primes
  must be x - 1 and x + 1. Primality of x - 1 forces x to be at least 3.
* Four successive pairs are four strictly increasing centers that exhaust
  the twin-prime centers in the closed interval from the first to the last.
* The set in main contains the spans of these quadruples with first center
  greater than 6. The least-element assertion gives both the lower bound
  and attainment, as illustrated by the centers 12, 18, 30, and 42.

A disproof would show either a smaller eligible span or that 30 is unattained.
-/

namespace OMA.S_oeis_a350542

abbrev TwinCenter (x : ℕ) : Prop :=
  Nat.Prime (x - 1) ∧ Nat.Prime (x + 1)

def FourSuccessiveTwins (x y z w : ℕ) : Prop :=
  x < y ∧ y < z ∧ z < w ∧ (Finset.Icc x w).filter TwinCenter = {x, y, z, w}

theorem main :
    IsLeast {d : ℕ | ∃ x y z : ℕ, 6 < x ∧ FourSuccessiveTwins x y z (x + d)} 30 := by
  sorry

end OMA.S_oeis_a350542
