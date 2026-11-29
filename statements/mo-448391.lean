import Mathlib

/-!
# Measurable eigenvalues for arbitrary complex matrices

Source: https://mathoverflow.net/questions/448391

The question asks whether the eigenvalues of a random matrix can be
chosen as measurable functions without assuming the matrix is Hermitian.

## Formalization notes

The spaces of complex matrices and tuples carry the product Borel
measurable structures. The theorem states that one can measurably label
all eigenvalues as a function of the matrix entries. Composing with a
measurable random matrix gives the eigenvalue random variables on its
sample space. The characteristic polynomial gives the eigenvalues with
their algebraic multiplicities, including repeated roots.
-/

namespace OMA.S_mo_448391

theorem main : ∀ n : ℕ,
    ∃ eigenvalues : (Fin n → Fin n → ℂ) → (Fin n → ℂ),
      Measurable eigenvalues ∧ ∀ A,
        (List.ofFn (eigenvalues A) : Multiset ℂ) = (Matrix.of A).charpoly.roots := by
  sorry

end OMA.S_mo_448391
