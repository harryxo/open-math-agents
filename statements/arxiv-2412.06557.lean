import Mathlib

/-!
# Hitting cycles through prescribed vertices or edges

Source: https://arxiv.org/abs/2412.06557
Credit: @harryxo

The abstract states that the edge version of the packing-versus-hitting inequality
fails in bidirected graphs. This is the qualitative failure established in
Proposition 2.8. There is a marked edge set for which the maximum number of
marked edges covered by edge-disjoint cycles is strictly less than the minimum
size of an edge set hitting all cycles that contain a marked edge.

Formalization notes:
* The vertices and edges of the finite graph have separate finite index types.
  Each edge has two distinct endpoints and a Boolean sign at each endpoint.
  Distinct edges may have the same endpoints and signs.
* A cycle is a nonempty edge set that is connected on its incident vertices.
  The cut condition expresses this connectivity. Each incident vertex must
  have one positive and one negative incidence, so the connected subgraph is
  a cycle and switches sign at every vertex.
* The separating bound in `main` upper-bounds every packing. Every edge set
  of size at most that bound misses some cycle that contains a marked edge.
  Since both extrema are over finite sets, this is equivalent to the strict
  inequality. A disproof would give the packing-versus-hitting inequality
  for every finite bidirected graph and every set of marked edges.
-/

namespace OMA.S_arxiv_2412_06557

structure BidirectedGraph (n m : ℕ) where
  left : Fin m → Fin n
  right : Fin m → Fin n
  leftSign : Fin m → Bool
  rightSign : Fin m → Bool
  loopless : ∀ e, left e ≠ right e

def BidirectedGraph.edgesAt {n m : ℕ} (G : BidirectedGraph n m)
    (C : Finset (Fin m)) (v : Fin n) (sign : Bool) : Finset (Fin m) :=
  C.filter fun e =>
    (G.left e = v ∧ G.leftSign e = sign) ∨ (G.right e = v ∧ G.rightSign e = sign)

def BidirectedGraph.IsCycle {n m : ℕ} (G : BidirectedGraph n m)
    (C : Finset (Fin m)) : Prop :=
  C.Nonempty ∧
    (∀ v, (G.edgesAt C v true).card = (G.edgesAt C v false).card ∧
      (G.edgesAt C v true).card ≤ 1) ∧
    ∀ A : Finset (Fin n),
      (∃ e ∈ C, G.left e ∈ A ∨ G.right e ∈ A) →
      (∃ e ∈ C, G.left e ∉ A ∨ G.right e ∉ A) →
      ∃ e ∈ C, (G.left e ∈ A ∧ G.right e ∉ A) ∨ (G.right e ∈ A ∧ G.left e ∉ A)

def BidirectedGraph.IsPacking {n m : ℕ} (G : BidirectedGraph n m)
    (P : Finset (Finset (Fin m))) : Prop :=
  (∀ C ∈ P, G.IsCycle C) ∧
  ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint C D

theorem main :
    ∃ (n m : ℕ) (G : BidirectedGraph n m) (F : Finset (Fin m)) (bound : ℕ),
      (∀ P, G.IsPacking P → ((P.biUnion id) ∩ F).card ≤ bound) ∧
      ∀ X : Finset (Fin m), X.card ≤ bound →
        ∃ C : Finset (Fin m), G.IsCycle C ∧ (C ∩ F).Nonempty ∧ Disjoint C X := by
  sorry

end OMA.S_arxiv_2412_06557
