import Mathlib

/-!
# Positions of the twos in A227761

Source: https://oeis.org/A227761
Credit: @harryxo

A227761 gives the largest gap between successive parts in the partition of n with the
smallest binary run-length code. Its conjectured positions of 2 are the terms of
A227786 starting at index 2. These are the squares of integers r ≥ 3 minus 2 for
odd r and minus 3 for even r.

Formalization notes:
* For a nonempty partition, k is the number of parts, b is the largest part, and
  gap j is the difference separating the j smallest parts from the rest.
  The smallest part is b minus the sum of the gaps. The partition has total
  k * b minus the sum of j times gap j.
* In the binary encoding from A227183, the runs from the most significant end
  have lengths 1 + gap (k - 1), …, 1 + gap 1, then the smallest part. The first
  run consists of ones. The total length is k + b - 1. At equal length the
  first differing run determines order, with shorter one-runs and longer
  zero-runs coming first. Every partition gives one such code and vice versa.
* The empty partition has no successive gap. For a nonempty partition, the
  largest gap is two exactly when every gap is at most two and one equals two.
  The least encoding exists since the one-part partition is a candidate and
  codes are ordered as natural numbers.
-/

namespace OMA.S_oeis_a227761

structure Encoding where
  parts : ℕ
  largest : ℕ
  gap : ℕ → ℕ

def indices (c : Encoding) : Finset ℕ := Finset.Ico 1 c.parts

def deficit (c : Encoding) : ℕ := ∑ j ∈ indices c, j * c.gap j

def gapSum (c : Encoding) : ℕ := ∑ j ∈ indices c, c.gap j

def Represents (n : ℕ) (c : Encoding) : Prop :=
  0 < c.parts ∧ gapSum c < c.largest ∧ n + deficit c = c.parts * c.largest

/-- Run length minus one, in order from the most significant end. -/
def repeatAt (c : Encoding) (i : ℕ) : ℕ :=
  if i = c.parts then c.largest - gapSum c - 1 else c.gap (c.parts - i)

def Earlier (c d : Encoding) : Prop :=
  c.parts + c.largest < d.parts + d.largest ∨
    (c.parts + c.largest = d.parts + d.largest ∧
      ∃ i : ℕ, 0 < i ∧ i ≤ c.parts ∧ i ≤ d.parts ∧
        (∀ t : ℕ, 0 < t → t < i → repeatAt c t = repeatAt d t) ∧
        ((Even i ∧ repeatAt d i < repeatAt c i) ∨
          (Odd i ∧ repeatAt c i < repeatAt d i)))

def Optimal (n : ℕ) (c : Encoding) : Prop :=
  Represents n c ∧ ∀ d : Encoding, Represents n d → ¬ Earlier d c

def GapTwo (c : Encoding) : Prop :=
  (∃ j ∈ indices c, c.gap j = 2) ∧ ∀ j ∈ indices c, c.gap j ≤ 2

theorem main : ∀ n : ℕ, 0 < n → ∀ c : Encoding, Optimal n c →
    (GapTwo c ↔ ∃ r : ℕ, 3 ≤ r ∧ n + (if Even r then 3 else 2) = r ^ 2) := by
  sorry

end OMA.S_oeis_a227761
