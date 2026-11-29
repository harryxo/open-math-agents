import Mathlib

/-!
# A243050 contains every composite Fermat number

Source: https://oeis.org/A243050

A243050 consists of composite integers for which dividing the integer minus one by the
binary period of its reciprocal gives an integral power of two. The entry states that it
contains all composite Fermat numbers. The theorem asserts this inclusion for every
Fermat index starting at zero.

## Formalization notes

* For an odd integer `n > 1`, the binary period of `1/n` is the multiplicative
  order of 2 modulo `n`, written `orderOf (2 : ZMod n)`. The entry records that
  every term is odd.
* The period times a natural power of two equals `n - 1`. This expresses the exact
  quotient and avoids truncating division in the naturals.
* `Nat.fermatNumber k` is the Fermat number `2 ^ (2 ^ k) + 1`, which is at least 3.
  For these numbers, `¬ (Nat.fermatNumber k).Prime` expresses compositeness.
* The listed Fermat numbers 4294967297 and 18446744073709551617 have periods
  64 and 128, giving quotients `2 ^ 26` and `2 ^ 57`.
-/

namespace OMA.S_oeis_a243050

/-- Membership in A243050. -/
def IsTerm (n : ℕ) : Prop :=
  1 < n ∧ Odd n ∧ ¬ n.Prime ∧ ∃ e : ℕ, n - 1 = orderOf (2 : ZMod n) * 2 ^ e

theorem main : ∀ k : ℕ, ¬ (Nat.fermatNumber k).Prime → IsTerm (Nat.fermatNumber k) := by
  sorry

end OMA.S_oeis_a243050
