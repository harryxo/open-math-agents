import Mathlib

/-!
# Convolution square roots of distributions on a finite cyclic group

Source: https://mathoverflow.net/questions/462586

Given a probability distribution on the cyclic group of order `p ≥ 2`, when is it the
convolution square of another probability distribution?

`main` states a finite test. Choose a complex square root at each Fourier coefficient,
fixing the choice at zero frequency to one. A probability square root exists exactly when
at least one such choice has a real, nonnegative inverse Fourier transform.

## Formalization notes

* The source uses the finite group of residues, represented by `ZMod p`, for any
  integer `p ≥ 2`. The nonzero instance follows from the lower bound.
* A probability distribution is its real-valued mass function with nonnegative values
  and sum one. Convolution sums over all residues with addition modulo `p`.
* Mathlib's discrete Fourier transform uses a counting-measure forward transform.
  The inverse divides by `p`. With this convention convolution transforms to
  ordinary pointwise multiplication, and the zero coefficient is the total mass.
* The test involves at most two square-root choices per frequency. It applies to every
  mass function, including distributions with the truncated Zipf weights in the question.
-/

namespace OMA.S_mo_462586

def IsDistribution {p : ℕ} [NeZero p] (q : ZMod p → ℝ) : Prop :=
  (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1

def convolution {p : ℕ} [NeZero p] {R : Type*} [Semiring R]
    (f g : ZMod p → R) (x : ZMod p) : R :=
  ∑ y, f y * g (x - y)

theorem main : ∀ (p : ℕ) [NeZero p], 2 ≤ p → ∀ (q : ZMod p → ℝ), IsDistribution q →
    ((∃ d : ZMod p → ℝ, IsDistribution d ∧ convolution d d = q) ↔
      ∃ roots : ZMod p → ℂ, roots 0 = 1 ∧
        (∀ k, roots k ^ 2 = ZMod.dft (fun x => (q x : ℂ)) k) ∧
        ∀ x, (ZMod.dft.symm roots x).im = 0 ∧ 0 ≤ (ZMod.dft.symm roots x).re) := by
  sorry

end OMA.S_mo_462586
