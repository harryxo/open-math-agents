import OMAStatements.S_mo_343787
import Mathlib

namespace OMA.P_mo_343787

open CategoryTheory OMA.S_mo_343787
open scoped DirectSum OMA.S_mo_343787

private theorem inclusion_add {A : Type*} [AddCommGroup A]
    (F : Discrete A ⥤ AddCommGrpCat) [F.OplaxMonoidal] (a b : A)
    (t : Fiber F (a + b)) :
    inclusion F (a + b) t =
      inclusion F a (split F a b t).1 + inclusion F b (split F a b t).2 := by
  classical
  let q := QuotientAddGroup.mk' (relationSubgroup F)
  let g := DirectSum.of (Fiber F) (a + b) t
  let g₀ := DirectSum.of (Fiber F) a (split F a b t).1
  let g₁ := DirectSum.of (Fiber F) b (split F a b t).2
  have hg : g - (g₀ + g₁) ∈ relationSubgroup F := by
    unfold relationSubgroup
    exact AddSubgroup.subset_closure ⟨a, b, t, rfl⟩
  have hz : q (g - (g₀ + g₁)) = 0 := (QuotientAddGroup.eq_zero_iff _).2 hg
  rw [map_sub, map_add, sub_eq_zero] at hz
  exact hz

end OMA.P_mo_343787

open CategoryTheory OMA.S_mo_343787 OMA.P_mo_343787
open scoped DirectSum OMA.S_mo_343787

theorem OMA.solution : type_of% @OMA.S_mo_343787.main := by
  intro A _ F _ C _ φ
  classical
  constructor
  · intro hφ
    let Ψ : (⨁ a : A, Fiber F a) →+ C := DirectSum.toAddMonoid φ
    have hker : relationSubgroup F ≤ Ψ.ker := by
      unfold relationSubgroup
      apply (AddSubgroup.closure_le _).2
      rintro g ⟨a, b, t, rfl⟩
      change Ψ (DirectSum.of (Fiber F) (a + b) t -
        (DirectSum.of (Fiber F) a (split F a b t).1 +
          DirectSum.of (Fiber F) b (split F a b t).2)) = 0
      rw [map_sub, map_add, sub_eq_zero]
      simpa only [Ψ, DirectSum.toAddMonoid_of] using hφ a b t
    let L := QuotientAddGroup.lift (relationSubgroup F) Ψ hker
    have hL (a : A) (t : Fiber F a) : L (inclusion F a t) = φ a t := by
      change Ψ (DirectSum.of (Fiber F) a t) = φ a t
      exact DirectSum.toAddMonoid_of φ a t
    refine ⟨L, hL, ?_⟩
    intro K hK
    apply QuotientAddGroup.addMonoidHom_ext (relationSubgroup F)
    apply DirectSum.addHom_ext
    intro a t
    exact (hK a t).trans (hL a t).symm
  · rintro ⟨L, hL, _⟩ a b t
    have heq := congrArg L (inclusion_add F a b t)
    simpa only [map_add, hL] using heq
