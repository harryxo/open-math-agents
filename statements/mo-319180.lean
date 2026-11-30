import Mathlib

/-!
# Refining monotone-light factorizations

Source: https://mathoverflow.net/questions/319180

Let (f : X \to Y) be a continuous map. Identify two points of (X) when they lie in
the same connected component of the same fiber. Suppose (f) is separated and locally
universally closed. Is the resulting quotient map closed? The question explicitly permits
assuming compact fibers.

Formalization notes:
* The local condition uses a neighborhood (U) inside each prescribed open neighborhood
  of (x), and a neighborhood (V) of (f(x)) containing (f(U)). Neither neighborhood
  is required to be open.
* For the continuous restricted map (U \to V), Mathlib's `IsProperMap` is equivalent
  to universal closedness by `isProperMap_iff_universally_closed`.
* The quotient uses equality of connected components computed inside fibers and has the
  quotient topology. The compact-fiber hypothesis is the option in the source question.
-/

namespace OMA.S_mo_319180

open Set Filter Topology

/-- The connected component of a point inside its fiber. -/
def fiberComponent {X Y : Type*} [TopologicalSpace X] (f : X → Y) (x : X) : Set X :=
  connectedComponentIn (f ⁻¹' {f x}) x

/-- The canonical map to the quotient by connected components of fibers. -/
def componentProjection {X Y : Type*} [TopologicalSpace X] (f : X → Y) :
    X → Quotient (Setoid.ker (fiberComponent f)) :=
  Quotient.mk _

/-- The source's local universal closedness condition for a continuous map. -/
def LocallyUniversallyClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ (x : X) (W : Set X), IsOpen W → x ∈ W →
    ∃ (U : Set X) (V : Set Y) (hUV : MapsTo f U V),
      U ∈ 𝓝 x ∧ U ⊆ W ∧ V ∈ 𝓝 (f x) ∧
        IsProperMap (fun z : U => (⟨f z, hUV z.property⟩ : V))

theorem main : ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
    Continuous f → IsSeparatedMap f → LocallyUniversallyClosed f →
    (∀ y : Y, IsCompact (f ⁻¹' {y})) → IsClosedMap (componentProjection f) := by
  sorry

end OMA.S_mo_319180
