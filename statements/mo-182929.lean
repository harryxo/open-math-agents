import Mathlib

/-!
# Hlawka inequality for a Lorentz quadratic form

Source: https://mathoverflow.net/questions/182929

Let $q$ be a non-degenerate quadratic form of signature $(1,n-1)$ (it is a hyperbolic
polynomial). Let $K$ be the future cone of $q$. Does $-\sqrt q$ satisfy the Hlawka inequality
over $K$? In other words, is it true that
$$\sqrt{q(x+y)}+\sqrt{q(y+z)}+\sqrt{q(z+x)}\ge\sqrt{q(x)}+\sqrt{q(y)}+\sqrt{q(z)}+\sqrt{q(x+y+z)}$$
for all $x,y,z\in K$?

The asker later reported that the answer is positive.

`main` states that the answer is yes. A disproof gives a dimension and three vectors of the
future cone violating the inequality.

Formalization notes:
* Every non-degenerate real quadratic form of signature $(1,n-1)$ becomes, after a linear change
  of coordinates, the Minkowski form $q(t,v)=t^2-\|v\|^2$ on $\mathbb R\times\mathbb R^{n-1}$
  (Sylvester's law of inertia); a linear change of coordinates maps the future cone onto the
  future cone and preserves the inequality. So we state the claim for the Minkowski form `q` on
  `ℝ × EuclideanSpace ℝ (Fin m)`, for every `m` (that is, for every `n = m + 1`).
* The future cone is taken to be the closed cone `K m = {(t, v) | ‖v‖ ≤ t}`, the closure of the
  component of `q > 0` containing `(1, 0)`. Stating the inequality on the closed cone is at least
  as strong as on the open cone, and matches the question, where `K` is a convex cone on which
  `f` is continuous (its matrix example uses the closed cone of positive semi-definite matrices).
* On `K m` the form `q` is nonnegative and so is every sum of elements of `K m`, so `Real.sqrt`
  is applied to nonnegative numbers only.
-/

namespace OMA.S_mo_182929

/-- The Minkowski quadratic form `q (t, v) = t ^ 2 - ‖v‖ ^ 2` of signature `(1, m)`. -/
noncomputable def q (m : ℕ) (x : ℝ × EuclideanSpace ℝ (Fin m)) : ℝ := x.1 ^ 2 - ‖x.2‖ ^ 2

/-- The closed future cone of `q`. -/
def K (m : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {x | ‖x.2‖ ≤ x.1}

theorem main : ∀ (m : ℕ) (x y z : ℝ × EuclideanSpace ℝ (Fin m)),
    x ∈ K m → y ∈ K m → z ∈ K m →
    Real.sqrt (q m x) + Real.sqrt (q m y) + Real.sqrt (q m z) + Real.sqrt (q m (x + y + z)) ≤
      Real.sqrt (q m (x + y)) + Real.sqrt (q m (y + z)) + Real.sqrt (q m (z + x)) := by
  sorry

end OMA.S_mo_182929
