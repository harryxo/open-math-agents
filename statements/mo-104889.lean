import Mathlib

/-!
# Odd integers are represented by 4 x^2 + 2 x y + 7 y^2 - z^3

Source: https://mathoverflow.net/questions/104889

The question asks which integers are integrally represented by the polynomial
4 x^2 + 2 x y + 7 y^2 - z^3. In its body the asker reports having found polynomial identities
showing that all odd numbers are represented, and lists explicit parametric families whose
values are 6n+1, 6n-3 and 6n+5 for every integer n.

`main` states this claim: for every odd integer m there are integers x, y, z with
4 x^2 + 2 x y + 7 y^2 - z^3 = m. A disproof would exhibit an odd integer that is not of this
form.

Formalization notes: this formalizes only the claim stated in the question body that all odd
numbers are represented, not the open question of which even integers are represented.
Represented integrally means with x, y, z ranging over the integers, so all variables are of
type ℤ and odd numbers are the odd integers (negative ones included, as the identities in the
question cover them for every integer n).
-/

namespace OMA.S_mo_104889

theorem main : ∀ m : ℤ, Odd m →
    ∃ x y z : ℤ, 4 * x ^ 2 + 2 * x * y + 7 * y ^ 2 - z ^ 3 = m := by sorry

end OMA.S_mo_104889
