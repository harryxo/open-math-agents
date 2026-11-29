import Mathlib

/-!
# Diagonal specialization of a multiple sum of rising and falling factorials

Source: https://mathoverflow.net/questions/415163

The question proposes the exact formula for (f(x,y,a,a)) obtained by setting the two
series variables equal in the displayed multiple sum. The theorem states that formula
coefficient by coefficient.

Formalization notes:
* `Ring.multichoose x i` is the rising factorial of `x` divided by `i!`.
  `Ring.choose x i` is the falling factorial divided by `i!`.
* For a coefficient of degree `N`, write `u = n+m-k` and `v = k` in the source sum.
  Group terms by `A = u+i+r` and `B = v+q+l`, where `A+B = N`.
  The factors `mixedRise` and `mixedFall` sum over the two decompositions of
  `i+r` and `l+q` respectively. The factor `u+v+1` counts the pairs
  `(n,m)` of nonnegative integers with `n+m=u+v`.
* The hypothesis excludes exactly the poles of the factorial denominators across
  the whole series. The proposed right side has coefficient
  `1 - N / ((x+y)^2 - 1)`. A characteristic-zero field allows the identity
  to be read with formal parameters in a rational function field.
-/

open Finset
open scoped BigOperators

namespace OMA.S_mo_415163

universe u

variable {K : Type u} [Field K] [CharZero K]

noncomputable def mixedRise (x y : K) (n : ℕ) : K :=
  ∑ ij ∈ antidiagonal n, Ring.multichoose x ij.1 * Ring.multichoose y ij.2

noncomputable def mixedFall (x y : K) (n : ℕ) : K :=
  ∑ ij ∈ antidiagonal n, Ring.choose x ij.1 * Ring.choose y ij.2

noncomputable def diagonalCoeff (x y : K) (N : ℕ) : K :=
  (∑ ab ∈ antidiagonal N,
    (∑ ur ∈ antidiagonal ab.1, ∑ vq ∈ antidiagonal ab.2,
      ((ur.1 : K) + (vq.1 : K) + 1) * mixedRise x y ur.2 *
        (-1 : K) ^ vq.1 * mixedFall x y vq.2) /
    (Ring.multichoose (x + y + 1) ab.1 * Ring.choose (x + y - 1) ab.2)) / (N + 1 : K)

theorem main : ∀ (K : Type u) [Field K] [CharZero K] (x y : K),
    (∀ k : ℕ, Ring.multichoose (x + y + 1) k ≠ 0 ∧ Ring.choose (x + y - 1) k ≠ 0) →
    ∀ N : ℕ, diagonalCoeff x y N = 1 - (N : K) / ((x + y) ^ 2 - 1) := by
  sorry

end OMA.S_mo_415163
