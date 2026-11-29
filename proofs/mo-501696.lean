import OMAStatements.S_mo_501696
import Mathlib

namespace OMA.P_mo_501696

/-- The finitely supported sequences of rationals. -/
def fin : Submodule ℚ (ℕ → ℚ) where
  carrier := {x | ∃ t : Finset ℕ, ∀ n, n ∉ t → x n = 0}
  zero_mem' := ⟨∅, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨t, ht⟩ ⟨u, hu⟩
    refine ⟨t ∪ u, fun n hn => ?_⟩
    rw [Finset.mem_union, not_or] at hn
    simp [ht n hn.1, hu n hn.2]
  smul_mem' := by
    rintro c x ⟨t, ht⟩
    exact ⟨t, fun n hn => by simp [ht n hn]⟩

lemma one_not_mem : (1 : ℕ → ℚ) ∉ fin := by
  rintro ⟨t, ht⟩
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset t
  have := ht n hn
  simp at this

lemma ind_mem (s : Finset ℕ) : (fun k => if k ∈ s then (1 : ℚ) else 0) ∈ fin :=
  ⟨s, fun n hn => by simp [hn]⟩

end OMA.P_mo_501696

open OMA.P_mo_501696 in
theorem OMA.solution : type_of% @OMA.S_mo_501696.main := by
  intro h
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem one_not_mem
    (Module.Projective.of_free)
  obtain ⟨s, α, hα⟩ := h ℚ f
  have hy : f (fun k => if k ∈ s then (1 : ℚ) else 0) = 0 := by
    have hmem : f (fun k => if k ∈ s then (1 : ℚ) else 0) ∈ fin.map f :=
      Submodule.mem_map_of_mem (ind_mem s)
    rw [hf2] at hmem
    exact hmem
  apply hf1
  rw [hα] at hy ⊢
  rw [← hy]
  apply Finset.sum_congr rfl
  intro k hk
  simp [hk]
