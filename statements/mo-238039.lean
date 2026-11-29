import Mathlib

/-!
# Sum over integer partitions of the product of the factorials of the parts

Source: https://mathoverflow.net/questions/238039

The question asks for something making tractable the sum, over all partitions of an integer `n`
into `k` parts, of the product of the factorials of all the parts. An answer on the page states
that this sum equals the coefficient of `x^n y^k` in
`(∏_{i=1}^∞ (1 - i! x^i y))^(-1)`.

`main` states this answer: writing `a n k` for the sum above and `A = ∑ a n k x^n y^k` for its
bivariate generating series, the infinite product `∏_{i ≥ 1} (1 - i! x^i y)` converges, and its
value `P` satisfies `P * A = 1`, so `A` is the inverse of the product. A disproof would show that
the coefficients of the inverse of this product are not the sums `a n k`.

## Formalization notes

* A partition of `n` is a `Nat.Partition n`; its parts form the multiset `p.parts` (all positive),
  the number of parts is `p.parts.card`, and the product of the factorials of the parts is
  `(p.parts.map Nat.factorial).prod`. So `a n k` is exactly the sum in the question; for `n = 0`
  the only partition is the empty one, giving `a 0 0 = 1` (empty product), matching the constant
  term of the inverse of the product.
* The bivariate series in `x, y` is modelled as a power series in `x` whose coefficients are power
  series in `y` with integer coefficients: `A = mk (fun n => mk (fun k => a n k))`, so the
  coefficient of `x^n y^k` is `a n k`.
* The factor `1 - i! x^i y` is `1 - C (i! * y) * x^i` (indexed by `i + 1` for `i : ℕ`, so that
  `i` ranges over the positive integers). The infinite product is taken with `HasProd` for the
  coefficientwise (pi) topology, the standard topology for formal power series, in which this
  product converges.
* `P * A = 1` in the commutative ring of power series states that `A` is the multiplicative
  inverse of the product, i.e. the coefficient of `x^n y^k` in the inverse is `a n k`.
-/

open PowerSeries PowerSeries.WithPiTopology

namespace OMA.S_mo_238039

/-- The sum, over all partitions of `n` into `k` parts, of the product of the factorials of the
parts. -/
def a (n k : ℕ) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p => p.parts.card = k),
    (p.parts.map Nat.factorial).prod

/-- The generating series `∑ a n k x^n y^k`, as a power series in `x` over `ℤ⟦y⟧`. -/
noncomputable def A : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk fun n => PowerSeries.mk fun k => (a n k : ℤ)

theorem main : ∃ P : PowerSeries (PowerSeries ℤ),
    HasProd (fun i : ℕ => (1 : PowerSeries (PowerSeries ℤ)) -
      PowerSeries.C (((i + 1).factorial : PowerSeries ℤ) * PowerSeries.X) *
        PowerSeries.X ^ (i + 1)) P ∧
    P * A = 1 := by
  sorry

end OMA.S_mo_238039
