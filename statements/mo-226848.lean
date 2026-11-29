import Mathlib

/-!
# Nontrivial conditions under which x+y+z divides 1 - xyz

Source: https://mathoverflow.net/questions/226848

Question (Enquirer, 2015-12-23): For any nonzero integers $(x, y, z)$ such that $x+y+z$
divides $1 - xyz$, it is easy to verify that $\gcd(x+y, z) = 1$. But what are the nontrivial
conditions such that the divisibility holds?

The only answer (partial) observes that with $X = y^2 z + y z^2 - y - z + 1$ one has
$(1 - Xyz)/(X + y + z) = 1 - yz$, so for all integers $y, z$ the triple $(X, y, z)$ satisfies
the divisibility.

`main` states both precise claims of the source:
1. the claim of the question: for nonzero integers `x, y, z` with `x + y + z ∣ 1 - x*y*z`,
   `gcd(x + y, z) = 1`;
2. the parametric family of the answer: for all integers `y, z`, with
   `X = y^2 z + y z^2 - y - z + 1`, `(X + y + z) * (1 - y*z) = 1 - X*y*z`; in particular
   `X + y + z ∣ 1 - X*y*z`.

A disproof would exhibit nonzero integers violating the gcd claim, or integers `y, z` for
which the identity of the answer fails.

Formalization notes:
* Integers are `ℤ`; divisibility is `Int` divisibility, so `0 ∣ a` means `a = 0`, matching
  the usual convention (the case `x + y + z = 0` is included, as in the source).
* `gcd(x + y, z)` is `Int.gcd (x + y) z`, the nonnegative gcd.
* The answer states the exact quotient `1 - yz`, which is recorded as the product identity
  (this form also covers the case `X + y + z = 0`, where the quotient is not defined).
* The open-ended part of the question (characterise all solutions) is not a precise claim and
  is not formalized.
-/

namespace OMA.S_mo_226848

theorem main :
    (∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 → (x + y + z) ∣ (1 - x * y * z) →
      Int.gcd (x + y) z = 1) ∧
    (∀ y z : ℤ,
      ((y ^ 2 * z + y * z ^ 2 - y - z + 1) + y + z) * (1 - y * z) =
        1 - (y ^ 2 * z + y * z ^ 2 - y - z + 1) * y * z) := by
  sorry

end OMA.S_mo_226848
