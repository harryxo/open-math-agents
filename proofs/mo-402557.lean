import OMAStatements.S_mo_402557
import Mathlib

open CategoryTheory FirstOrder FirstOrder.Language

namespace OMA.P_mo_402557

universe u v w

private theorem exists_conjunction {L : FirstOrder.Language.{u, v}} (s : Finset L.Sentence) :
    ∃ ψ : L.Sentence, ∀ (X : Type w) [L.Structure X],
      (X ⊨ ψ) ↔ ∀ φ ∈ s, X ⊨ φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨⊤, fun X _ => by simp⟩
  | @insert φ s hφ ih =>
      obtain ⟨ψ, hψ⟩ := ih
      exact ⟨φ ⊓ ψ, fun X _ => by simp [hψ X]⟩

end OMA.P_mo_402557

open OMA.S_mo_402557 OMA.P_mo_402557

theorem OMA.solution : type_of% @OMA.S_mo_402557.main := by
  classical
  intro σ τ S T C D F
  constructor
  · rintro ⟨Γ, hΓ⟩ U M hequiv
    rw [hΓ]
    refine (Theory.model_iff Γ).2 ?_
    intro φ hφ
    apply (elementarilyEquivalent_iff.mp hequiv φ).mp
    apply (Ultraproduct.sentence_realize φ).mpr
    exact Filter.Eventually.of_forall fun A => by
      have hA : F.obj A ∈ Set.range F.obj := Set.mem_range_self A
      rw [hΓ] at hA
      exact (Theory.model_iff Γ).mp hA φ hφ
  · intro hclosed
    let Γ : τ.Theory := {φ | ∀ A : Models S C, ((F.obj A).model : Type _) ⊨ φ}
    refine ⟨Γ, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨A, rfl⟩
      exact (Theory.model_iff Γ).mpr fun φ hφ => hφ A
    · intro M hM
      change (M.model : Type _) ⊨ Γ at hM
      -- Every finite part of the complete theory of M holds at some image object.
      have hfinite (s : Finset τ.Sentence)
          (hs : ∀ φ ∈ s, (M.model : Type _) ⊨ φ) :
          ∃ A : Models S C, ∀ φ ∈ s, ((F.obj A).model : Type _) ⊨ φ := by
        obtain ⟨ψ, hψ⟩ := exists_conjunction s
        by_contra hnone
        have hnot : ψ.not ∈ Γ := fun A =>
          (Sentence.realize_not ((F.obj A).model : Type _)).mpr fun h =>
            hnone ⟨A, (hψ _).mp h⟩
        exact (Sentence.realize_not (M.model : Type _)).mp
          ((Theory.model_iff Γ).mp hM _ hnot) ((hψ _).mpr hs)
      let truthSet (φ : τ.Sentence) : Set (Models S C) :=
        {A | ((F.obj A).model : Type _) ⊨ φ}
      let family := truthSet '' τ.completeTheory (M.model : Type _)
      have hFIP (s : Finset (Set (Models S C))) (hs : (↑s : Set _) ⊆ family) :
          (⋂₀ (↑s : Set (Set (Models S C)))).Nonempty := by
        have hpreimage (B : s) : ∃ φ : τ.completeTheory (M.model : Type _), truthSet φ = B.val := by
          obtain ⟨φ, hp, heq⟩ := hs B.property
          exact ⟨⟨φ, hp⟩, heq⟩
        choose φ hφ using hpreimage
        let sentences := s.attach.image fun B => (φ B).val
        have hsentences (p : τ.Sentence) (hp : p ∈ sentences) : (M.model : Type _) ⊨ p := by
          obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hp
          exact (φ B).property
        obtain ⟨A, hA⟩ := hfinite sentences hsentences
        refine ⟨A, Set.mem_sInter.mpr ?_⟩
        intro B hB
        let B' : s := ⟨B, hB⟩
        change A ∈ B'.val
        rw [← hφ B']
        exact hA _ (Finset.mem_image.mpr ⟨B', Finset.mem_attach _ _, rfl⟩)
      obtain ⟨U, hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty family hFIP
      let P := Filter.Product (U : Filter (Models S C)) (fun A => ((F.obj A).model : Type _))
      have : P ⊨ τ.completeTheory (M.model : Type _) := by
        refine (Theory.model_iff _).mpr ?_
        intro φ hφ
        exact (Ultraproduct.sentence_realize φ).mpr (hU (Set.mem_image_of_mem truthSet hφ))
      exact hclosed U M
        (elementarilyEquivalent_iff.mpr (realize_iff_of_model_completeTheory (M.model : Type _) P))
