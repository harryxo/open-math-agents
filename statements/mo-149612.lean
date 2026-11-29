import Mathlib

/-!
# Is Eisenstein's map from binary cubic forms really injective when Δ > 0?

Source: https://mathoverflow.net/questions/149612

The question considers the binary cubic forms
`C(x,y) = a x^3 + b x^2 y + c x y^2 + d y^3 = (a,b,c,d)`, in particular
`C₃ = (1,3,-33,-113)` and `C₄ = (2,18,36,-15)` (both of discriminant 22356 > 0), with Hessian
quadratic covariant `(b^2 - 3ac, bc - 9ad, c^2 - 3bd)`. The asker states that `C₃` and `C₄`
should belong to different `GL₂(ℤ)` classes of binary cubic forms but have the same Hessian,
and asks why this does not contradict Eisenstein's result that sending `SL₂(ℤ)` classes of
binary cubic forms of positive discriminant to the `SL₂(ℤ)` classes of their Hessians is
injective (have I overlooked something?).

`main` states the concrete claim on which the question rests: `C₃` and `C₄` have the same
Hessian, and they are not `GL₂(ℤ)`-equivalent (hence not `SL₂(ℤ)`-equivalent either). So the
asker's data are correct: the pair is a genuine example of two inequivalent forms of positive
discriminant with the same Hessian. A disproof would show that the asker miscomputed (the
Hessians differ, or the two forms are equivalent after all).

Formalization notes:
* `cubic a b c d` is the form `(x, y) ↦ a x^3 + b x^2 y + c x y^2 + d y^3` on `ℤ × ℤ`, and
  `hessian a b c d` is the triple `(b^2 - 3ac, bc - 9ad, c^2 - 3bd)` exactly as in the question.
* `GL2Equiv f g` says that `g` is obtained from `f` by an integral substitution
  `(x, y) ↦ (p x + q y, r x + s y)` of determinant `±1`, possibly multiplied by a sign `ε = ±1`.
  The sign covers both common conventions for the `GL₂(ℤ)` action on cubic forms (the plain
  substitution, and the twisted one that multiplies by `det⁻¹`), so `¬ GL2Equiv` is at least as
  strong as inequivalence under either convention. `SL₂(ℤ)`-equivalence is the special case
  `p s - q r = 1`, `ε = 1`.
* Equality of Hessians is equality of the coefficient triples, which in particular gives equal
  `SL₂(ℤ)` classes of the Hessian forms.
-/

namespace OMA.S_mo_149612

/-- The binary cubic form `(a, b, c, d)`. -/
def cubic (a b c d : ℤ) (x y : ℤ) : ℤ :=
  a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3

/-- The Hessian quadratic covariant `(b^2 - 3ac, bc - 9ad, c^2 - 3bd)` of `(a, b, c, d)`. -/
def hessian (a b c d : ℤ) : ℤ × ℤ × ℤ :=
  (b ^ 2 - 3 * a * c, b * c - 9 * a * d, c ^ 2 - 3 * b * d)

/-- `g` is `GL₂(ℤ)`-equivalent to `f` (up to an overall sign). -/
def GL2Equiv (f g : ℤ → ℤ → ℤ) : Prop :=
  ∃ p q r s ε : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧ (ε = 1 ∨ ε = -1) ∧
    ∀ x y : ℤ, g x y = ε * f (p * x + q * y) (r * x + s * y)

theorem main :
    hessian 1 3 (-33) (-113) = hessian 2 18 36 (-15) ∧
      ¬ GL2Equiv (cubic 1 3 (-33) (-113)) (cubic 2 18 36 (-15)) := by
  sorry

end OMA.S_mo_149612
