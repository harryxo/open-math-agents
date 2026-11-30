import Mathlib

/-!
# Similar complicated closed forms for A112486 and A112493

Source: https://mathoverflow.net/questions/490377
Credit: @harryxo

The question asks whether two triple sums built from Stirling numbers give the
row polynomials of the two recursively defined arrays A112486 and A112493.

Formalization notes
* `T₁` and `T₂` use the given initial rows and recurrences. The recurrence at
  column zero omits the term coming from column minus one, as in the source.
* `closedForm` uses the inclusive bounds 0 ≤ k ≤ j ≤ i ≤ n. Its argument is
  `Nat.stirlingSecond` for the first identity and `Nat.stirlingFirst` for the
  second. The latter is unsigned.
* All arithmetic in the triple sums is rational, including the division by
  factorials and the sign. Testing equality for every rational x expresses
  polynomial equality over ℚ, since ℚ is infinite.
* `main` asserts both identities for every row and every rational x. A disproof
  would exhibit a failing identity at some row and evaluation point.
-/

open scoped BigOperators

namespace OMA.S_mo_490377

def T₁ : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (n + 1) * T₁ n 0
  | n + 1, k + 1 =>
      (n + 1 + (k + 1)) * T₁ n (k + 1) + (n + 1 + k) * T₁ n k

def T₂ : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => T₂ n 0
  | n + 1, k + 1 => (k + 2) * T₂ n (k + 1) + (n + 1 + k) * T₂ n k

def closedForm (stirling : ℕ → ℕ → ℕ) (n : ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1), ∑ k ∈ Finset.range (j + 1),
    (stirling (n + j - k) (j - k) : ℚ) * (n + i).factorial *
      x ^ k * (x + 1) ^ (j - k) * (-1) ^ (n + j + k) /
      ((n + j - k).factorial * (i - j).factorial * k.factorial)

theorem main : ∀ (n : ℕ) (x : ℚ),
    closedForm Nat.stirlingSecond n x = ∑ k ∈ Finset.range (n + 1), (T₁ n k : ℚ) * x ^ k ∧
    closedForm Nat.stirlingFirst n x = ∑ k ∈ Finset.range (n + 1), (T₂ n k : ℚ) * x ^ k := by
  sorry

end OMA.S_mo_490377
