import OMAStatements.S_mo_374930
import Mathlib

open scoped MonoidAlgebra
open OMA.S_mo_374930

namespace OMA.P_mo_374930

variable {k G : Type*} [Field k] [Group G]

/-- The augmentation sends every group basis vector to one. -/
private noncomputable def augmentation :
    (Representation.leftRegular k G).IntertwiningMap (Representation.trivial k G k) where
  toLinearMap := (MonoidAlgebra.lift k k G (1 : G →* k)).toLinearMap
  isIntertwining' g := by
    apply MonoidAlgebra.lhom_ext'
    intro a
    apply LinearMap.ext
    intro c
    simp [MonoidAlgebra.lift_single, smul_eq_mul]

private theorem augmentation_single (g : G) (c : k) :
    augmentation (MonoidAlgebra.single g c) = c := by
  change MonoidAlgebra.lift k k G (1 : G →* k) (MonoidAlgebra.single g c) = c
  simp [MonoidAlgebra.lift_single, smul_eq_mul]

private theorem discrete_of_smooth_regular [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {x : k[G]} (hx : x ≠ 0)
    (hs : IsSmoothVector (Representation.leftRegular k G) x) : DiscreteTopology G := by
  obtain ⟨K, _, hOpen, hFix⟩ := hs
  have hCoeff : x.coeff ≠ 0 := by
    intro h
    apply hx
    exact MonoidAlgebra.coeff_injective (by simpa using h)
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hCoeff
  have hFinite : (K : Set G).Finite := by
    apply Set.Finite.of_injOn (f := fun g : G => g * a) ?_
      (fun _ _ _ _ h => mul_right_cancel h) x.coeff.support.finite_toSet
    intro g hg
    change g * a ∈ x.coeff.support
    rw [Finsupp.mem_support_iff]
    have hc := congrArg (fun y : k[G] => y.coeff (g * a)) (hFix g hg)
    have hEq : x.coeff a = x.coeff (g * a) := by
      simpa only [Representation.coeff_ofMulAction, smul_eq_mul, inv_mul_cancel_left] using hc
    rw [← hEq]
    exact Finsupp.mem_support_iff.mp ha
  apply discreteTopology_of_isOpen_singleton_one
  have hOne : ({1} : Set G) ⊆ K := Set.singleton_subset_iff.mpr K.one_mem
  rw [← Set.sdiff_sdiff_cancel_left hOne]
  exact hOpen.sdiff (hFinite.subset Set.sdiff_subset).isClosed

end OMA.P_mo_374930

theorem OMA.solution : type_of% @OMA.S_mo_374930.main := by
  intro k G _ _ _ _ _ hBasis
  constructor
  · intro h
    let f : (Representation.leftRegular k G).IntertwiningMap
        (Representation.trivial k G k) := OMA.P_mo_374930.augmentation
    have hf : Function.Surjective f := by
      intro c
      exact ⟨MonoidAlgebra.single 1 c, OMA.P_mo_374930.augmentation_single 1 c⟩
    have hTrivial : IsSmoothVector (Representation.trivial k G k) 1 := by
      obtain ⟨K, hKCompact, hKOpen, _⟩ := hBasis Set.univ Filter.univ_mem
      exact ⟨K, hKCompact, hKOpen, fun _ _ => rfl⟩
    obtain ⟨x, hx, hfx⟩ := h _ _ _ _ f hf 1 hTrivial
    apply OMA.P_mo_374930.discrete_of_smooth_regular (x := x) _ hx
    rintro rfl
    exact zero_ne_one ((map_zero f).symm.trans hfx)
  · intro hG V W _ _ _ _ ρ σ f hf w _
    letI : DiscreteTopology G := hG
    obtain ⟨v, hv⟩ := hf w
    refine ⟨v, ⟨⊥, ?_, isOpen_discrete _, ?_⟩, hv⟩
    · rw [Subgroup.coe_bot]
      exact isCompact_singleton
    · intro g hg
      obtain rfl := Subgroup.mem_bot.mp hg
      simp
