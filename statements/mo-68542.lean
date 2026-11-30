import Mathlib

/-!
# A Frobenius norm bound for a matrix quadratic maximization

Source: https://mathoverflow.net/questions/68542

The question asks for a closed form or an upper bound for the trace
objective over complex matrices satisfying the stated trace constraint.
The theorem gives an explicit upper bound for every feasible matrix.

Formalization notes:
* The row and column counts of the variable matrix are independent. The
  fixed matrices have the dimensions needed by the three traces.
* The real parts express the real objective and constraint in complex
  matrix notation. The first trace is real under the positive semidefinite
  hypotheses and the last two traces are complex conjugates.
* All matrix norms in the bound are Frobenius norms. The constraint is
  the squared Frobenius norm of the variable matrix bounded by the budget.
-/

namespace OMA.S_mo_68542

open Matrix
open scoped ComplexOrder Matrix.Norms.Frobenius

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ)
    (r : ℝ) (X : Matrix (Fin m) (Fin n) ℂ),
    A.PosSemidef → B.PosSemidef → (trace (X * Xᴴ)).re ≤ r →
    (trace (A * X * B * Xᴴ) + trace (C * X) + trace (Cᴴ * Xᴴ)).re ≤
      ‖A‖ * ‖B‖ * r + 2 * ‖C‖ * Real.sqrt r := by
  sorry

end OMA.S_mo_68542
