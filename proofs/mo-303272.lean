import OMAStatements.S_mo_303272
import Mathlib

open CategoryTheory
open scoped BigOperators

namespace OMA.P_mo_303272

open OMA.S_mo_303272

theorem laplacian_apply (G : Multigraph) (x : Fin G.n → ℤ) (v : Fin G.n) :
    (laplacian G).mulVecLin x v = valence G v * x v -
      ∑ w ∈ Finset.univ.filter (fun w => 0 < G.multiplicity v w), x w := by
  rw [Matrix.mulVecLin_apply, laplacian, Matrix.sub_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec_diagonal]
  congr 1
  simp only [Matrix.mulVec, dotProduct, adjacency, Matrix.of_apply, Finset.sum_filter,
    ite_mul, one_mul, zero_mul]

theorem laplacian_precomp {G H : Multigraph} (f : Cover G H)
    (x : Fin H.n → ℤ) (v : Fin G.n) :
    (laplacian G).mulVecLin (x ∘ f.val) v = (laplacian H).mulVecLin x (f.val v) := by
  simp only [laplacian_apply, Function.comp_apply]
  rw [(f.property v).1]
  congr 1
  have hcov := (f.property v).2
  refine Finset.sum_bij (fun w _ => f.val w) ?_ ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hcov.mapsTo (Finset.mem_filter.mp hw).2⟩
  · intro w hw u hu heq
    exact hcov.injOn (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hu).2 heq
  · intro w hw
    obtain ⟨u, hu, heq⟩ := hcov.surjOn (Finset.mem_filter.mp hw).2
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, heq⟩
  · intro w _
    rfl

def pullLattice {G H : Multigraph} (f : Cover G H) : lattice H →+ lattice G where
  toFun x := ⟨x.val ∘ f.val, by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨y ∘ f.val, ?_⟩
    funext v
    exact (laplacian_precomp f y v).trans (congrFun hy (f.val v))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

universe u

def latticeFunctor : Multigraphᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj G := AddCommGrpCat.of (ULift.{u} (lattice G.unop))
  map f := AddCommGrpCat.ofHom
    { toFun := fun x => ⟨pullLattice f.unop x.down⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id G := by rfl
  map_comp f g := by rfl

end OMA.P_mo_303272

theorem OMA.solution : type_of% @OMA.S_mo_303272.main := by
  refine ⟨OMA.P_mo_303272.latticeFunctor, fun _ => AddEquiv.ulift, ?_⟩
  intro G H f x
  rfl
