import Mathlib

/-!
# How many lines can a hypersurface contain before containing their span?

Source: https://mathoverflow.net/questions/264313
Credit: @harryxo

Let a degree-`d` hypersurface in `k^n` contain distinct lines through a
nonsingular point, all lying in a plane of dimension less than `n`. Over a
field of characteristic zero, can there be arbitrarily many such lines
without the hypersurface containing their span?

The theorem gives an affirmative answer by exhibiting fixed ambient dimension
and degree for which the number of lines is unbounded.

Formalization notes:
* The hypersurface is the zero locus of a multivariate polynomial of total
  degree `d`. At a nonsingular point, some partial derivative is nonzero.
* A line through `x` has a nonzero direction `v` and consists of the points
  `x + t • v` for scalars `t`. Distinct lines are distinct sets of points.
* The plane is the translate by `x` of `H`, the linear span of the directions.
  The dimension condition is `Module.finrank k H < n`.
* An arbitrary lower bound `N` is met by a finite family of at least `N` lines.
  The ambient dimension and degree are chosen before `N`.
-/

namespace OMA.S_mo_264313

def lineThrough {k : Type*} [Field k] {n : ℕ} (x v : Fin n → k) :
    Set (Fin n → k) :=
  Set.range fun t : k => x + t • v

theorem main : ∀ (k : Type*) [Field k] [CharZero k], ∃ n d : ℕ, ∀ N : ℕ,
    ∃ M : ℕ, N ≤ M ∧
    ∃ (f : MvPolynomial (Fin n) k) (x : Fin n → k)
      (H : Submodule k (Fin n → k)) (v : Fin M → Fin n → k),
      f.totalDegree = d ∧ Module.finrank k H < n ∧ MvPolynomial.eval x f = 0 ∧
      (∃ j, MvPolynomial.eval x (MvPolynomial.pderiv j f) ≠ 0) ∧
      (∀ i, v i ≠ 0) ∧ Function.Injective (fun i => lineThrough x (v i)) ∧
      Submodule.span k (Set.range v) = H ∧
      (∀ i (t : k), MvPolynomial.eval (x + t • v i) f = 0) ∧
      (∃ w ∈ H, MvPolynomial.eval (x + w) f ≠ 0) := by
  sorry

end OMA.S_mo_264313
