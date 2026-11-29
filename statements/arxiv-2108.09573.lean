import Mathlib

/-!
# Metric dimension bounds at minimum degree at least three

Source: https://arxiv.org/abs/2108.09573
Credit: @harryxo

Sedlar and Škrekovski, Proposition 18. For any connected graph of minimum degree
at least three, the vertex and edge metric dimensions are each strictly less
than twice the cyclomatic number minus one.

Formalization notes:
* Finite simple graphs are represented on `Fin n` with a decidable adjacency relation.
  Connectivity follows the convention in the introduction of the paper.
* The distance to an unordered edge is the minimum of the distances to its two endpoints.
  A resolving set distinguishes any two distinct vertices, respectively any two distinct edges,
  by their distances from some member of the set.
* Each metric dimension is the minimum cardinality of a resolving set of the appropriate kind.
  We use integers for the cyclomatic number to express the subtraction in its defining formula.
* The statement uses the full minimum-degree-three range of Proposition 18.
-/

namespace OMA.S_arxiv_2108_09573

/-- Distance from a vertex to the nearer endpoint of an unordered edge. -/
noncomputable def edgeDist {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (e : Sym2 (Fin n)) : ℕ :=
  Sym2.lift ⟨fun a b => min (G.dist v a) (G.dist v b), fun _ _ => min_comm _ _⟩ e

def ResolvesVertices {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u v : Fin n, (∀ s ∈ S, G.dist s u = G.dist s v) → u = v

def ResolvesEdges {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, (∀ s ∈ S, edgeDist G s e = edgeDist G s f) → e = f

noncomputable def metricDim {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Fin n), S.card = k ∧ ResolvesVertices G S}

noncomputable def edgeMetricDim {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Fin n), S.card = k ∧ ResolvesEdges G S}

def cycleRank {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℤ :=
  (G.edgeFinset.card : ℤ) - n + 1

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      (∀ v, 3 ≤ G.degree v) →
      (metricDim G : ℤ) < 2 * cycleRank G - 1 ∧
        (edgeMetricDim G : ℤ) < 2 * cycleRank G - 1 := by
  sorry

end OMA.S_arxiv_2108_09573
