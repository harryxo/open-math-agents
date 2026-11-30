import Mathlib

/-!
# Expectation of a class function on a finite-group random walk

Source: https://mathoverflow.net/questions/293457

The question asks for an upper bound on the absolute difference between the expectation of a
class function after (k) steps of a central random walk and its uniform expectation, given an
expansion of the function in irreducible characters. The answer gives the bound obtained by
summing the nontrivial character contributions.

Formalization notes:
* A probability law is represented by an element of the complex group algebra with nonnegative
  real coefficients summing to one. Ring powers are convolution powers, including the point
  mass at the identity at time zero.
* The source question also writes a sum of absolute values before the expectation difference.
  The two expressions can differ. The target below is the absolute expectation difference
  in the title and in the source answer.
* The sum may be indexed by any finite family of irreducible complex representations, with
  zero terms for trivial representations. The character ratio is the trace of the step
  operator on a representation divided by its dimension.
-/

open scoped BigOperators MonoidAlgebra Classical

namespace OMA.S_mo_293457

noncomputable def characterRatio {G : Type*} [Group G] [Fintype G]
    (Q : ℂ[G]) (V : FDRep ℂ G) : ℂ :=
  (∑ g : G, Q.coeff g * V.character g) / (Module.finrank ℂ V : ℂ)

theorem main : ∀ {G : Type*} [Group G] [Fintype G] {ι : Type*} [Fintype ι]
    (Q : ℂ[G]) (k : ℕ) (V : ι → FDRep ℂ G)
    [∀ i, Representation.IsIrreducible (V i).ρ]
    (a : ι → ℂ) (f : G → ℂ)
    (hprob : ∀ g, 0 ≤ (Q.coeff g).re ∧ (Q.coeff g).im = 0)
    (hmass : ∑ g : G, Q.coeff g = 1)
    (hclass : ∀ g h : G, Q.coeff (h * g * h⁻¹) = Q.coeff g)
    (hf : ∀ g, f g = ∑ i : ι, a i * (V i).character g),
    ‖∑ g : G, f g * ((Q ^ k).coeff g - (Fintype.card G : ℂ)⁻¹)‖ ≤
      ∑ i : ι, if Representation.IsTrivial (V i).ρ then 0 else
        ‖a i‖ * ‖characterRatio Q (V i)‖ ^ k * (Module.finrank ℂ (V i) : ℝ) := by
  sorry

end OMA.S_mo_293457
