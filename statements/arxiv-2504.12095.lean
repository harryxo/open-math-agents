import Mathlib

/-!
# The Gray graph is pseudo 2-factor isomorphic

Source: https://arxiv.org/abs/2504.12095

The Gray graph is pseudo 2-factor isomorphic. Section 2 gives the cycle types of its
two-factors, each with an odd number of cycles.

Formalization notes:
* Vertices 0 through 26 represent the points of a three-by-three-by-three grid, numbered
  in base three. Vertices 27 through 53 represent its coordinate lines, in three families.
  Adjacency is incidence of a point with one of its three coordinate lines.
* A two-factor is a subgraph on the same vertex type that has degree two everywhere.
  Its connected components are its cycles. The theorem says their parity is the same
  in any two such factors.
-/

namespace OMA.S_arxiv_2504_12095

def pointLines (p : ℕ) : List (Fin 54) :=
  [Fin.ofNat 54 (27 + p / 3), Fin.ofNat 54 (36 + p / 9 * 3 + p % 3),
    Fin.ofNat 54 (45 + p % 9)]

def grayNeighbors (v : Fin 54) : List (Fin 54) :=
  let n := v.val
  if n < 27 then pointLines n
  else if n < 36 then
    let base := (n - 27) * 3
    [Fin.ofNat 54 base, Fin.ofNat 54 (base + 1), Fin.ofNat 54 (base + 2)]
  else if n < 45 then
    let base := (n - 36) / 3 * 9 + (n - 36) % 3
    [Fin.ofNat 54 base, Fin.ofNat 54 (base + 3), Fin.ofNat 54 (base + 6)]
  else
    let base := n - 45
    [Fin.ofNat 54 base, Fin.ofNat 54 (base + 9), Fin.ofNat 54 (base + 18)]

def gray : SimpleGraph (Fin 54) where
  Adj v w := w ∈ grayNeighbors v
  symm := by
    have h : ∀ v : Fin 54,
        (grayNeighbors v).all (fun w => decide (v ∈ grayNeighbors w)) = true := by decide +kernel
    exact ⟨fun {v w} hw => of_decide_eq_true (List.all_eq_true.mp (h v) w hw)⟩
  loopless := by
    have h : ∀ v : Fin 54, v ∉ grayNeighbors v := by decide +kernel
    exact ⟨h⟩

theorem main : ∀ (H K : SimpleGraph (Fin 54)) [DecidableRel H.Adj] [DecidableRel K.Adj],
    H ≤ gray → H.IsRegularOfDegree 2 → K ≤ gray → K.IsRegularOfDegree 2 →
      Nat.card H.ConnectedComponent % 2 = Nat.card K.ConnectedComponent % 2 := by
  sorry

end OMA.S_arxiv_2504_12095
