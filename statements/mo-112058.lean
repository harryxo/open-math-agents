import Mathlib

/-!
# Two deficiencies of a bipartite graph

Source: https://mathoverflow.net/questions/112058

For a finite bipartite graph with parts A and B, the A-deficiency is the maximum
of the size of X minus the size of its neighborhood over all subsets X of A.
The other deficiency is the maximum of the number of odd components after
deleting S minus the size of S over all vertex subsets S. The question asks
for a direct proof that the second deficiency equals the size of B minus the
size of A plus twice the A-deficiency.

## Formalization notes

The right part B is the complement of A in the finite vertex type, and the
adjacency hypothesis says that each edge crosses the partition. Deleting S
means inducing the graph on the subtype of vertices outside S. An odd
component contributes one exactly when the fiber of the connected-component
map over that component has odd cardinality. Both maxima and their terms are
integers, so all subtractions have their usual signed meaning. A disproof
would give a finite bipartite graph for which the displayed identity fails.
-/

namespace OMA.S_mo_112058

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

noncomputable def neighbors (G : SimpleGraph V) (X : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∃ x ∈ X, G.Adj x v

noncomputable def deficiencyA (G : SimpleGraph V) (A : Finset V) : ℤ :=
  A.powerset.sup' ⟨∅, by simp⟩
    (fun X => (X.card : ℤ) - (neighbors G X).card)

def remaining (G : SimpleGraph V) (S : Finset V) : SimpleGraph {v : V // v ∉ S} :=
  G.induce {v | v ∉ S}

noncomputable def oddComponents (G : SimpleGraph V) (S : Finset V) : ℤ := by
  classical
  let H := remaining G S
  letI := Fintype.ofFinite H.ConnectedComponent
  exact ∑ c : H.ConnectedComponent,
    if Odd ((Finset.univ.filter fun v => H.connectedComponentMk v = c).card)
    then 1 else 0

noncomputable def deficiency (G : SimpleGraph V) : ℤ :=
  (Finset.univ : Finset V).powerset.sup' ⟨∅, by simp⟩
    (fun S => oddComponents G S - S.card)

theorem main :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V),
      (∀ ⦃v w⦄, G.Adj v w → (v ∈ A ↔ w ∉ A)) →
      deficiency G = ((Finset.univ \ A).card : ℤ) - A.card + 2 * deficiencyA G A := by
  sorry

end OMA.S_mo_112058
