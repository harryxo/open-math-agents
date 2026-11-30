import Mathlib

/-!
# An edge coloring problem

Source: https://mathoverflow.net/questions/330784

This formalizes the explicitly posed case of question 1 with exactly `k` vertices.
The graph has maximum degree `k - 1` and chromatic index `k`. Given two distinct
edges incident with a vertex `v`, the question asks whether they can be the only
pair of incident edges with the same color in a coloring with `k` available colors.

Formalization notes:
* A coloring maps the unordered edges in `G.edgeSet` to `Fin k`.
  `EdgeColorable G n` requires distinct colors whenever two distinct edges share
  an endpoint. Colorability at `k` and failure at every smaller `n` state
  that the chromatic index is `k`.
* The two prescribed edges are `{v,u}` and `{v,w}`, where both adjacencies hold
  and `u ≠ w`. The conclusion gives them the same color and says that any equal
  colors at an incident pair must be at those two edges, in either order.
* `main` states existence of this coloring for every graph and pair of edges
  in the indicated case. A disproof would exhibit such a graph and pair for
  which no coloring has the required conflict.
-/

namespace OMA.S_mo_330784

universe u

def EdgeColorable {V : Type u} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ color : G.edgeSet → Fin n,
    ∀ ⦃x y z : V⦄ (hxy : G.Adj x y) (hxz : G.Adj x z), y ≠ z →
      color ⟨s(x, y), hxy⟩ ≠ color ⟨s(x, z), hxz⟩

theorem main : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ), Fintype.card V = k → G.maxDegree = k - 1 →
    EdgeColorable G k → (∀ n < k, ¬ EdgeColorable G n) →
    ∀ (v u w : V) (hvu : G.Adj v u) (hvw : G.Adj v w), u ≠ w →
      ∃ color : G.edgeSet → Fin k,
        color ⟨s(v, u), hvu⟩ = color ⟨s(v, w), hvw⟩ ∧
        ∀ ⦃x y z : V⦄ (hxy : G.Adj x y) (hxz : G.Adj x z), y ≠ z →
          color ⟨s(x, y), hxy⟩ = color ⟨s(x, z), hxz⟩ →
          x = v ∧ ((y = u ∧ z = w) ∨ (y = w ∧ z = u)) := by
  sorry

end OMA.S_mo_330784
