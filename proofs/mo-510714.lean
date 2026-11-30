import OMAStatements.S_mo_510714
import Mathlib

namespace OMA.P_mo_510714

open CategoryTheory OMA.S_mo_510714

universe u v

variable {C : Type u} [Category.{v} C]
variable [DecidableEq C] [∀ X Y : C, DecidableEq (X ⟶ Y)]
variable {arrows : List (ArrowRow C)}

private theorem pair_mem (complete : ∀ a, a ∈ arrows) (p : ParallelPair C) :
    p ∈ parallelPairs arrows := by
  obtain ⟨X, Y, f, g, hne⟩ := p
  simp only [parallelPairs, List.mem_flatMap, List.mem_filterMap]
  refine ⟨⟨X, Y, f⟩, complete _, ⟨X, Y, g⟩, complete _, ?_⟩
  simp [asParallelPair, hne]

private theorem source_mem_iff (complete : ∀ a, a ∈ arrows) (p : ParallelPair C) (G : C) :
    G ∈ distinguishingSources arrows p ↔ ∃ k : G ⟶ p.source, k ≫ p.left ≠ k ≫ p.right := by
  rw [distinguishingSources, List.mem_filterMap]
  constructor
  · rintro ⟨⟨X, Y, k⟩, _, hk⟩
    change (if h : Y = p.source then
        if (k ≫ eqToHom h) ≫ p.left = (k ≫ eqToHom h) ≫ p.right then none else some X
      else none) = some G at hk
    split at hk
    · rename_i h
      split at hk
      · simp at hk
      · rename_i hne
        obtain rfl := Option.some.inj hk
        exact ⟨k ≫ eqToHom h, hne⟩
    · simp at hk
  · rintro ⟨k, hk⟩
    exact ⟨⟨G, p.source, k⟩, complete _, by simp [hk]⟩

private theorem target_mem_iff (complete : ∀ a, a ∈ arrows) (p : ParallelPair C) (G : C) :
    G ∈ distinguishingTargets arrows p ↔ ∃ k : p.target ⟶ G, p.left ≫ k ≠ p.right ≫ k := by
  rw [distinguishingTargets, List.mem_filterMap]
  constructor
  · rintro ⟨⟨X, Y, k⟩, _, hk⟩
    change (if h : p.target = X then
        if p.left ≫ (eqToHom h ≫ k) = p.right ≫ (eqToHom h ≫ k) then none else some Y
      else none) = some G at hk
    split at hk
    · rename_i h
      split at hk
      · simp at hk
      · rename_i hne
        obtain rfl := Option.some.inj hk
        exact ⟨eqToHom h ≫ k, hne⟩
    · simp at hk
  · rintro ⟨k, hk⟩
    exact ⟨⟨p.target, G, k⟩, complete _, by simp [hk]⟩

private theorem separator_iff_tests (complete : ∀ a, a ∈ arrows) (G : C) :
    IsSeparator G ↔ ∀ p ∈ parallelPairs arrows, G ∈ distinguishingSources arrows p := by
  rw [isSeparator_def]
  constructor
  · intro h p _
    apply (source_mem_iff complete p G).2
    by_contra! hall
    exact p.distinct (h p.left p.right hall)
  · intro h X Y f g heq
    by_contra hne
    let p : ParallelPair C := ⟨X, Y, f, g, hne⟩
    obtain ⟨k, hk⟩ := (source_mem_iff complete p G).1 (h p (pair_mem complete p))
    exact hk (heq k)

private theorem coseparator_iff_tests (complete : ∀ a, a ∈ arrows) (G : C) :
    IsCoseparator G ↔ ∀ p ∈ parallelPairs arrows, G ∈ distinguishingTargets arrows p := by
  rw [isCoseparator_def]
  constructor
  · intro h p _
    apply (target_mem_iff complete p G).2
    by_contra! hall
    exact p.distinct (h p.left p.right hall)
  · intro h X Y f g heq
    by_contra hne
    let p : ParallelPair C := ⟨X, Y, f, g, hne⟩
    obtain ⟨k, hk⟩ := (target_mem_iff complete p G).1 (h p (pair_mem complete p))
    exact hk (heq k)

private theorem arrow_table_nonempty (complete : ∀ a, a ∈ arrows) :
    (!arrows.isEmpty) = true ↔ Nonempty C := by
  cases arrows with
  | nil =>
      have hempty : ¬ Nonempty C := by
        rintro ⟨X⟩
        have := complete ⟨X, X, 𝟙 X⟩
        simp at this
      simp [hempty]
  | cons a rest =>
      simp [show Nonempty C from ⟨a.source⟩]

private theorem common_iff (hasObject : Bool) (hobject : hasObject = true ↔ Nonempty C)
    (tests : List (List C)) :
    hasCommonCandidate hasObject tests = true ↔ ∃ G : C, ∀ candidates ∈ tests, G ∈ candidates := by
  cases tests with
  | nil =>
      change hasObject = true ↔ ∃ G : C, ∀ candidates : List C, candidates ∈ [] → G ∈ candidates
      rw [hobject]
      constructor
      · rintro ⟨G⟩
        exact ⟨G, by simp⟩
      · rintro ⟨G, _⟩
        exact ⟨G⟩
  | cons first rest => simp [hasCommonCandidate]

end OMA.P_mo_510714

open OMA.S_mo_510714 OMA.P_mo_510714

theorem OMA.solution : type_of% @OMA.S_mo_510714.main := by
  intro C _ _ _ arrows complete
  constructor
  · rw [hasGenerator, common_iff _ (arrow_table_nonempty complete)]
    simp only [List.forall_mem_map, ← separator_iff_tests complete]
  · rw [hasCogenerator, common_iff _ (arrow_table_nonempty complete)]
    simp only [List.forall_mem_map, ← coseparator_iff_tests complete]
