import OMAStatements.S_mo_310129
import Mathlib

open scoped BigOperators
open OMA.S_mo_310129

namespace OMA.P_mo_310129

private theorem sum_indicator {α : Type*} [DecidableEq α] (s t : Finset α) :
    (∑ a ∈ s, if a ∈ t then (1 : ℤ) else 0) = (s ∩ t).card := by
  rw [← Finset.sum_filter]
  have h : s.filter (· ∈ t) = s ∩ t := by
    ext a
    simp
  rw [h]
  simp

private theorem card_eq_subsetCount {n : ℕ} (allowed : Fin n → Finset (Fin n)) :
    ((assignments allowed).card : ℤ) = subsetCount allowed := by
  classical
  let ranks : Finset (Fin n) := Finset.univ
  let choices := Fintype.piFinset allowed
  let misses (j : Fin n) : Finset (Fin n → Fin n) :=
    Finset.univ.filter fun f => ¬ ∃ i, f i = j
  let weight (f : Fin n → Fin n) : ℤ := if f ∈ choices then 1 else 0
  have hWeight (s : Finset (Fin n → Fin n)) :
      (∑ f ∈ s, weight f) = (s ∩ choices).card :=
    sum_indicator s choices
  have hValid : ranks.inf (fun j => (misses j)ᶜ) ∩ choices = assignments allowed := by
    ext f
    simp [ranks, choices, assignments, misses, Finset.mem_inf, and_comm]
  have hAvoid (missing : Finset (Fin n)) :
      missing.inf misses ∩ choices =
        Fintype.piFinset (fun i => (allowed i).filter (· ∉ missing)) := by
    ext f
    simp only [choices, misses, Finset.mem_inter, Finset.mem_inf, Finset.mem_filter,
      Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hMiss, hAllowed⟩ i
      exact ⟨hAllowed i, fun hi => hMiss (f i) hi ⟨i, rfl⟩⟩
    · intro h
      refine ⟨?_, fun i => (h i).1⟩
      rintro j hj ⟨i, rfl⟩
      exact (h i).2 hj
  calc
    ((assignments allowed).card : ℤ) =
        ∑ f ∈ ranks.inf (fun j => (misses j)ᶜ), weight f := by
          rw [hWeight, hValid]
    _ = ∑ missing ∈ ranks.powerset,
          (-1 : ℤ) ^ missing.card • ∑ f ∈ missing.inf misses, weight f :=
      Finset.inclusion_exclusion_sum_inf_compl ranks misses weight
    _ = subsetCount allowed := by
      unfold subsetCount
      apply Finset.sum_congr rfl
      intro missing _
      rw [hWeight, hAvoid, Fintype.card_piFinset, Nat.cast_prod, zsmul_eq_mul, Int.cast_id]

private theorem filter_eq_forceRank {n : ℕ} (allowed : Fin n → Finset (Fin n))
    (piece rank : Fin n) :
    (assignments allowed).filter (fun f => f piece = rank) =
      assignments (forceRank allowed piece rank) := by
  ext f
  simp only [assignments, forceRank, Fintype.mem_piFinset, Finset.mem_filter,
    forall_and, forall_eq]
  constructor
  · rintro ⟨⟨hAllowed, hSurj⟩, hRank⟩
    exact ⟨⟨hAllowed, hRank⟩, hSurj⟩
  · rintro ⟨⟨hAllowed, hRank⟩, hSurj⟩
    exact ⟨⟨hAllowed, hSurj⟩, hRank⟩

end OMA.P_mo_310129

open OMA.P_mo_310129

theorem OMA.solution : type_of% @OMA.S_mo_310129.main := by
  intro n allowed piece rank _
  have hCount (A : Fin n → Finset (Fin n)) :
      ((assignments A).card : ℚ) = (subsetCount A : ℚ) := by
    rw [← card_eq_subsetCount A, Int.cast_natCast]
  rw [filter_eq_forceRank, hCount, hCount]
