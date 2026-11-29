import Mathlib

/-!
# Orthomorphisms arising from diagonally cyclic Steiner Latin squares

Source: https://mathoverflow.net/questions/18124
Credit: @harryxo

The question asks which orthomorphisms of the labelled cyclic group are the
first rows of diagonally cyclic Steiner Latin squares.

Formalization notes:
* A label is a residue in `ZMod n` for positive `n`. An orthomorphism is a
  bijection σ such that x ↦ σ x - x is also a bijection.
* A Steiner Latin square is represented by its binary operation. Idempotence,
  symmetry and the identity L i (L i j) = j characterize the tables of Steiner
  triple systems: each pair of distinct labels i, j has the unique third label
  L i j. The same identities ensure the rows and columns are permutations.
* The diagonal shift is by one in the fixed labelling. The theorem characterizes
  the first rows by σ 0 = 0, involutivity, and σ x = x + σ (-x).
-/

namespace OMA.S_mo_18124

def IsSteinerSquare {n : ℕ} (L : ZMod n → ZMod n → ZMod n) : Prop :=
  (∀ i, L i i = i) ∧ (∀ i j, L i j = L j i) ∧ (∀ i j, L i (L i j) = j)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (σ : ZMod n → ZMod n),
    Function.Bijective σ → Function.Bijective (fun i ↦ σ i - i) →
    ((∃ L : ZMod n → ZMod n → ZMod n,
      IsSteinerSquare L ∧ (∀ i j, L (i + 1) (j + 1) = L i j + 1) ∧
        (∀ j, L 0 j = σ j)) ↔
      σ 0 = 0 ∧ Function.Involutive σ ∧ ∀ i, σ i = i + σ (-i)) := by
  sorry

end OMA.S_mo_18124
