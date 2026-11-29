import Mathlib

/-!
# The rank-zero distance formula for degree-bounded residuals

Source: https://arxiv.org/html/2611.19322#S4.Thmtheorem2
Credit: @harryxo

Theorem 4.2 gives the squared distance from a real symmetric matrix to the
class of symmetric residuals with bounded off-diagonal degree. The distance
is the total off-diagonal weight minus the weight of a maximum-weight
matching with the stated degree budget. The theorem gives both the
Frobenius and the dimension-normalized formulas.

Formalization notes
* An edge is an unordered pair of distinct indices, stored once by requiring
  the smaller index first. A symmetric matrix is determined by its diagonal
  and by its entries on those pairs. The squared Frobenius distance counts
  each such off-diagonal entry twice.
* Each feasible matching has at most `budget` edges incident to each vertex.
  A residual can have any diagonal and can use any subset of a feasible
  matching for its nonzero off-diagonal entries.
* `IsLeast` expresses the squared distance by the attained minimum over
  residuals. The weight is `2 * Y[i,j]^2`. The working norm is the Frobenius
  norm divided by the positive dimension `p`, so its squared distances and
  weights are multiplied by `((p : ℝ) ^ 2)⁻¹`.
* A disproof would exhibit a matrix and degree budget for which the claimed
  extremal matching or one of the squared-distance formulas fails.
-/

namespace OMA.S_arxiv_2611_19322

abbrev Edge (p : ℕ) := {e : Fin p × Fin p // e.1 < e.2}

structure SymmetricEntries (p : ℕ) where
  diagonal : Fin p → ℝ
  upper : Edge p → ℝ

def Feasible {p : ℕ} (budget : ℕ) (support : Finset (Edge p)) : Prop :=
  ∀ i : Fin p, (support.filter fun e => e.val.1 = i ∨ e.val.2 = i).card ≤ budget

def SupportedOn {p : ℕ} (R : SymmetricEntries p) (support : Finset (Edge p)) : Prop :=
  ∀ e : Edge p, e ∉ support → R.upper e = 0

def IsResidual {p : ℕ} (budget : ℕ) (R : SymmetricEntries p) : Prop :=
  ∃ support : Finset (Edge p), Feasible budget support ∧ SupportedOn R support

noncomputable def matchingWeight {p : ℕ} (Y : SymmetricEntries p)
    (support : Finset (Edge p)) : ℝ :=
  ∑ e ∈ support, 2 * (Y.upper e) ^ 2

noncomputable def frobeniusSq {p : ℕ} (Y R : SymmetricEntries p) : ℝ :=
  (∑ i, (Y.diagonal i - R.diagonal i) ^ 2) + ∑ e, 2 * (Y.upper e - R.upper e) ^ 2

theorem main :
    ∀ (p budget : ℕ), 0 < p → ∀ (Y : SymmetricEntries p),
      ∃ best : Finset (Edge p), Feasible budget best ∧
        (∀ support, Feasible budget support → matchingWeight Y support ≤ matchingWeight Y best) ∧
        IsLeast {value : ℝ | ∃ R, IsResidual budget R ∧ frobeniusSq Y R = value}
          (matchingWeight Y Finset.univ - matchingWeight Y best) ∧
        IsLeast {value : ℝ | ∃ R, IsResidual budget R ∧ ((p : ℝ) ^ 2)⁻¹ * frobeniusSq Y R = value}
          (((p : ℝ) ^ 2)⁻¹ * matchingWeight Y Finset.univ -
            ((p : ℝ) ^ 2)⁻¹ * matchingWeight Y best) := by
  sorry

end OMA.S_arxiv_2611_19322
