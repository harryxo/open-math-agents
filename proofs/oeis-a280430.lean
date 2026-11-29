import OMAStatements.S_oeis_a280430
import Mathlib

namespace OMA.P_oeis_a280430

open OMA.S_oeis_a280430

private lemma idx_three (j : ℕ) : idx (j + 3) = idx j + 2 := by
  unfold idx
  omega

private lemma idx_six (j : ℕ) : idx (j + 6) = idx j + 4 := by
  unfold idx
  omega

private lemma fib_stride (n : ℕ) :
    (Nat.fib (n + 4) : ℤ) + Nat.fib n = 3 * (Nat.fib (n + 2) : ℤ) := by
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
    Nat.fib_add_two (n := n + 1)
  have h4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) :=
    Nat.fib_add_two (n := n + 2)
  omega

private lemma fib_filter (j r : ℕ) :
    fibAt (j + 6) r - 3 * fibAt (j + 3) r + fibAt j r = 0 := by
  unfold fibAt
  rw [idx_six, idx_three, add_right_comm (idx j) 4 r, add_right_comm (idx j) 2 r]
  have h := fib_stride (idx j + r)
  omega

-- A factor 1 - 3x³ + x⁶ cancels the unweighted Fibonacci terms.
private lemma first_filter (j : ℕ) :
    a (j + 6) - 3 * a (j + 3) + a j =
      6 * fibAt (j + 6) 3 - 9 * fibAt (j + 3) 3 - 2 * (idx j : ℤ) - 10 := by
  simp only [a, idx_six, idx_three, Nat.cast_add, Nat.cast_ofNat]
  linear_combination ((j : ℤ) - 1) * fib_filter j 3 - 2 * fib_filter j 2

-- The second factor cancels the remaining Fibonacci terms.
private lemma second_filter (j : ℕ) :
    a (j + 12) - 6 * a (j + 9) + 11 * a (j + 6) - 6 * a (j + 3) + a j =
      2 * (idx j : ℤ) + 14 := by
  have h0 := first_filter j
  have h3 := first_filter (j + 3)
  have h6 := first_filter (j + 6)
  have f3 := fib_filter (j + 3) 3
  have f6 := fib_filter (j + 6) 3
  simp only [Nat.add_assoc, Nat.reduceAdd, idx_three, Nat.cast_add, Nat.cast_ofNat]
    at h3 h6 f3 f6
  omega

private lemma convolution_tail (j : ℕ) :
    (∑ i ∈ Finset.range 17,
      denominator i * (if i ≤ j + 16 then a (j + 16 - i) else 0)) =
      numerator (j + 16) := by
  have hz : numerator (j + 16) = 0 := by
    unfold numerator
    rw [List.getElem?_eq_none (by simp)] <;> rfl
  have hbound (i : ℕ) (hi : i ≤ 16) : i ≤ j + 16 := by omega
  have hshift (i : ℕ) (hi : i ≤ 16) : j + 16 - i = j + (16 - i) := by omega
  rw [hz]
  simp (disch := decide) [Finset.sum_range_succ, denominator, hbound, hshift]
  have h0 := second_filter j
  have h1 := second_filter (j + 1)
  have h3 := second_filter (j + 3)
  have h4 := second_filter (j + 4)
  have hidx : idx (j + 4) = idx (j + 1) + 2 := idx_three (j + 1)
  rw [hidx] at h4
  simp only [Nat.add_assoc, Nat.reduceAdd, idx_three, Nat.cast_add, Nat.cast_ofNat]
    at h1 h3 h4
  omega

end OMA.P_oeis_a280430

open OMA.S_oeis_a280430 OMA.P_oeis_a280430

theorem OMA.solution : type_of% @OMA.S_oeis_a280430.main := by
  intro j
  by_cases hj : j < 16
  · interval_cases j <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 16 := ⟨j - 16, by omega⟩
    exact convolution_tail k
