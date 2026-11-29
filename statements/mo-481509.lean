import Mathlib

/-!
# A Coulomb-like representation of symmetric matrices with zero diagonal

Source: https://mathoverflow.net/questions/481509

The first edit asks whether every symmetric matrix with zero diagonal can be written as
$w_{ij} = \langle m_i, m_j \rangle |x_i-x_j|^2$.

`main` states that such a representation exists for every real symmetric matrix
with zero diagonal. A disproof would exhibit a matrix for which no such representation exists.

Formalization notes:
* A real matrix of size `n` is indexed by `Fin n`. Symmetry and zero diagonal are
  imposed entrywise.
* The dimensions of the mass and position vectors may be different and are
  existentially quantified. The two sums express the Euclidean inner product
  and squared Euclidean distance, respectively.
* The equality holds for every pair of indices, including the diagonal.
* This is the representation question in the first edit, where the squared distance
  multiplies the inner product.
-/

namespace OMA.S_mo_481509

theorem main : ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, W i j = W j i) → (∀ i, W i i = 0) →
    ∃ (dMass dPos : ℕ) (m : Fin n → Fin dMass → ℝ) (x : Fin n → Fin dPos → ℝ),
      ∀ i j, W i j = (∑ k, m i k * m j k) * (∑ k, (x i k - x j k) ^ 2) := by
  sorry

end OMA.S_mo_481509
