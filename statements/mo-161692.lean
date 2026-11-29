import Mathlib

/-!
# The free category on a reflexive graph preserves weak pullbacks

Source: https://mathoverflow.net/questions/161692
Credit: @harryxo

The question asks whether the free-category monad on reflexive graphs preserves
weak pullbacks. The theorem states that the answer is yes.

Formalization notes:
* A reflexive graph has vertex and edge types, source and target, and a chosen
  identity edge at each vertex. Its morphisms preserve all of these operations.
* The underlying reflexive graph of the free category has the same vertices.
  Its edges are composable lists of nonidentity edges, with endpoints recorded
  so the empty list represents the identity at a specific vertex.
* The functor maps edges in a list and then drops images that are identities.
* A weak pullback is a commutative square such that every compatible pair of
  morphisms has a lift. The lift is allowed to depend on the pair.
-/

universe u

namespace OMA.S_mo_161692

structure Graph where
  Vertex : Type u
  Edge : Type u
  src : Edge → Vertex
  tgt : Edge → Vertex
  identity : Vertex → Edge
  src_identity : ∀ x, src (identity x) = x
  tgt_identity : ∀ x, tgt (identity x) = x

structure Hom (G H : Graph.{u}) where
  vertex : G.Vertex → H.Vertex
  edge : G.Edge → H.Edge
  map_src : ∀ e, H.src (edge e) = vertex (G.src e)
  map_tgt : ∀ e, H.tgt (edge e) = vertex (G.tgt e)
  map_identity : ∀ x, edge (G.identity x) = H.identity (vertex x)

def Hom.then {G H K : Graph} (f : Hom G H) (g : Hom H K) : Hom G K where
  vertex x := g.vertex (f.vertex x)
  edge e := g.edge (f.edge e)
  map_src e := by rw [g.map_src, f.map_src]
  map_tgt e := by rw [g.map_tgt, f.map_tgt]
  map_identity x := by rw [f.map_identity, g.map_identity]

def IsIdentity (G : Graph) (e : G.Edge) : Prop := e = G.identity (G.src e)

def IsPath (G : Graph) (x y : G.Vertex) : List G.Edge → Prop
  | [] => x = y
  | e :: es => G.src e = x ∧ IsPath G (G.tgt e) y es

structure PathEdge (G : Graph) where
  src : G.Vertex
  tgt : G.Vertex
  edges : List G.Edge
  composable : IsPath G src tgt edges
  reduced : ∀ e ∈ edges, ¬ IsIdentity G e

def paths (G : Graph) : Graph where
  Vertex := G.Vertex
  Edge := PathEdge G
  src := PathEdge.src
  tgt := PathEdge.tgt
  identity x := ⟨x, x, [], rfl, by simp⟩
  src_identity _ := rfl
  tgt_identity _ := rfl

noncomputable def mapList {G H : Graph} (f : Hom G H) (l : List G.Edge) :
    List H.Edge := by
  classical
  exact l.filterMap fun e ↦ if IsIdentity H (f.edge e) then none else some (f.edge e)

noncomputable def mapPaths {G H : Graph} (f : Hom G H) : Hom (paths G) (paths H) where
  vertex := f.vertex
  edge p :=
    { src := f.vertex p.src
      tgt := f.vertex p.tgt
      edges := mapList f p.edges
      composable := by
        classical
        have aux (l : List G.Edge) {x y : G.Vertex} (hl : IsPath G x y l) :
            IsPath H (f.vertex x) (f.vertex y) (mapList f l) := by
          induction l generalizing x with
          | nil => exact congrArg f.vertex hl
          | cons e l ih =>
            obtain ⟨he, hl⟩ := hl
            have hs : H.src (f.edge e) = f.vertex x := (f.map_src e).trans (congrArg _ he)
            have ht := f.map_tgt e
            have htail := ih hl
            simp only [mapList, List.filterMap_cons]
            split_ifs with hi
            · have hsame : f.vertex (G.tgt e) = f.vertex x := by
                exact ht.symm.trans ((congrArg H.tgt hi).trans ((H.tgt_identity _).trans hs))
              rw [← hsame]
              exact htail
            · exact ⟨hs, ht.symm ▸ htail⟩
        exact aux p.edges p.composable
      reduced := by
        classical
        intro e he
        obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp he
        split_ifs at hd with hi
        exact (Option.some.inj hd) ▸ hi }
  map_src _ := rfl
  map_tgt _ := rfl
  map_identity _ := rfl

def IsWeakPullback {A B C D : Graph.{u}} (p : Hom A B) (q : Hom A C)
    (f : Hom B D) (g : Hom C D) : Prop :=
  p.then f = q.then g ∧
    ∀ (X : Graph.{u}) (a : Hom X B) (b : Hom X C), a.then f = b.then g →
      ∃ lift : Hom X A, lift.then p = a ∧ lift.then q = b

theorem main : ∀ (A B C D : Graph) (p : Hom A B) (q : Hom A C)
    (f : Hom B D) (g : Hom C D), IsWeakPullback p q f g →
      IsWeakPullback (mapPaths p) (mapPaths q) (mapPaths f) (mapPaths g) := by
  sorry

end OMA.S_mo_161692
