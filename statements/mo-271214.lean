import Mathlib

/-!
# Cardinality of compact doubling metric spaces with fast growing covering numbers

Source: https://mathoverflow.net/questions/271214
Credit: @harryxo

The question asks whether the continuum-cardinality conclusion for fast-growing
covering numbers of compact ultrametric spaces extends to arbitrary compact doubling
metric spaces. `main` asserts the extension for positive doubling dimension.

Formalization notes:
* `Covers` uses open metric balls with centers in the ambient space. `Doubling k`
  says every ball can be covered by at most `k` balls of half its radius.
* At the least doubling factor `k`, the doubling dimension in the source is
  `log₂ k`. The statement takes `k ≥ 2`, the positive-dimensional case.
* The growth condition at radius `2⁻ⁿ` is a lower bound `c * k^n` on the cardinality
  of every finite cover for all sufficiently large `n`. Monotonicity in the radius
  gives the equivalent lower bound at all sufficiently small radii, up to a constant.
* The conclusion compares the cardinality of the space to the continuum.
-/

namespace OMA.S_mo_271214

open Set Metric
open scoped Cardinal

universe u

noncomputable def radius (n : ℕ) : ℝ := (1 / 2) ^ n

def Covers {X : Type u} [MetricSpace X] (S : Finset X) (r : ℝ) (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ a ∈ S, x ∈ ball a r

def Doubling (X : Type u) [MetricSpace X] (k : ℕ) : Prop :=
  ∀ (x : X) (r : ℝ), 0 < r → ∃ S : Finset X, S.card ≤ k ∧ Covers S (r / 2) (ball x r)

theorem main : ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (k : ℕ),
    2 ≤ k → Doubling X k →
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ S : Finset X,
      Covers S (radius n) univ → c * (k : ℝ) ^ n ≤ (S.card : ℝ)) →
    Cardinal.mk X = 𝔠 := by
  sorry

end OMA.S_mo_271214
