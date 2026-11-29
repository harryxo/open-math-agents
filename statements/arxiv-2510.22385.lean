import Mathlib

/-!
# Two t-analogues of the tree inversion enumerator

Source: https://arxiv.org/abs/2510.22385
Credit: @harryxo

The abstract states that the two families of bivariate enumerators differ.
Their definitions appear in Section 1 and their first difference is listed
in Table 1.

Formalization notes:
* A rooted labeled tree is given by the parent of every nonroot vertex.
  Vertex 0 is absorbing, and every parent chain reaches it in at most n
  steps on n+1 vertices. Each tree has a unique such parent function.
* A leaf is a nonroot vertex with no children. A tree inversion is a pair
  i < j of nonroot labels for which j occurs on the path from i to the root.
* Parking preferences are zero-indexed. Testing that at least j+1 cars
  prefer one of the first j+1 spaces is the sorted-preference criterion.
  The cosum and strict excedance count use the corresponding one-based
  preferences and car labels.
* Coordinates 0 and 1 of the polynomial ring represent q and t. The
  statement compares the two families for positive n. A disproof would
  show that their polynomials agree at every positive index.
-/

namespace OMA.S_arxiv_2510_22385

def parentStep {n : ℕ} (p : Fin n → Fin (n + 1)) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cases 0 p

abbrev IsRootedTree {n : ℕ} (p : Fin n → Fin (n + 1)) : Prop :=
  ∀ i : Fin n, (parentStep p)^[n] i.succ = 0

def treeLeaves {n : ℕ} (p : Fin n → Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin n => ∀ j : Fin n, p j ≠ i.succ).card

def treeInversions {n : ℕ} (p : Fin n → Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ ∃ k : Fin (n + 1), (parentStep p)^[k.val] ij.1.succ = ij.2.succ).card

abbrev IsParking {n : ℕ} (p : Fin n → Fin n) : Prop :=
  ∀ j : Fin n, j.val + 1 ≤ (Finset.univ.filter fun i => p i ≤ j).card

def parkingCosum {n : ℕ} (p : Fin n → Fin n) : ℕ :=
  (n + 1).choose 2 - ∑ i, ((p i).val + 1)

def parkingExcedances {n : ℕ} (p : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter fun i => i < p i).card

noncomputable def treeEnumerator (n : ℕ) : MvPolynomial (Fin 2) ℕ :=
  ∑ p : Fin n → Fin (n + 1), if IsRootedTree p then
    MvPolynomial.X 0 ^ treeInversions p * MvPolynomial.X 1 ^ (treeLeaves p - 1)
  else 0

noncomputable def parkingEnumerator (n : ℕ) : MvPolynomial (Fin 2) ℕ :=
  ∑ p : Fin n → Fin n, if IsParking p then
    MvPolynomial.X 0 ^ parkingCosum p * MvPolynomial.X 1 ^ parkingExcedances p
  else 0

theorem main : ∃ n : ℕ, 0 < n ∧ treeEnumerator n ≠ parkingEnumerator n := by
  sorry

end OMA.S_arxiv_2510_22385
