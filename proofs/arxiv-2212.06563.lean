import OMAStatements.S_arxiv_2212_06563
import Mathlib

namespace OMA.P_arxiv_2212_06563

open OMA.S_arxiv_2212_06563

/-- Adjacency of the 5-cycle on `Fin 5`. -/
def c5adj (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

theorem c5adj_symm (i j : Fin 5) (h : c5adj i j) : c5adj j i := by
  unfold c5adj at h ⊢
  exact h.symm

theorem c5adj_irrefl (i : Fin 5) : ¬ c5adj i i := by
  unfold c5adj
  revert i
  decide

/-- The 5-cycle on `Fin 5`. -/
def C5 : SimpleGraph (Fin 5) := ⟨c5adj, ⟨c5adj_symm⟩, ⟨c5adj_irrefl⟩⟩

theorem C5_adj (i j : Fin 5) : C5.Adj i j ↔ (j = i + 1 ∨ i = j + 1) := Iff.rfl

instance C5dec : DecidableRel C5.Adj := fun i j => decidable_of_iff _ (C5_adj i j).symm

theorem count_le (S : Finset (Fin 5)) :
    ((S ×ˢ S).filter (fun p => C5.Adj p.1 p.2)).card ≤ 2 * S.card := by
  have hsub : (S ×ˢ S).filter (fun p => C5.Adj p.1 p.2) ⊆
      S.biUnion (fun u => ({(u, u + 1), (u, u - 1)} : Finset (Fin 5 × Fin 5))) := by
    rintro ⟨u, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hu, -⟩, hadj⟩ := hp
    rw [C5_adj] at hadj
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨u, hu, ?_⟩
    rcases hadj with h | h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, eq_sub_of_add_eq h.symm⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ S, ({(u, u + 1), (u, u - 1)} : Finset (Fin 5 × Fin 5)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S, 2 := Finset.sum_le_sum (fun _ _ => Finset.card_le_two)
    _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem mad_C5 : MadLt C5 (4 * ((4 : ℕ) : ℚ) / (((4 : ℕ) : ℚ) + 2)) := by
  intro S hS
  have hpos : (0 : ℚ) < S.card := by exact_mod_cast hS.card_pos
  have hc : (((S ×ˢ S).filter (fun p => C5.Adj p.1 p.2)).card : ℚ) ≤ 2 * S.card := by
    exact_mod_cast count_le S
  unfold avgDegOn
  rw [div_lt_iff₀ hpos]
  norm_num
  linarith

theorem adj_succ (v : Fin 5) : C5.Adj v (v + 1) := (C5_adj v (v + 1)).2 (Or.inl rfl)

theorem pm_ne : ∀ v : Fin 5, v + 1 ≠ v - 1 := by decide

theorem nbr_filter (f : Fin 5 → Fin 4) (v : Fin 5) (a : Fin 4) :
    Finset.univ.filter (fun u => C5.Adj v u ∧ f u = a) =
      ({v + 1, v - 1} : Finset (Fin 5)).filter (fun u => f u = a) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, C5_adj]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨Or.inl h1, h2⟩
    · exact ⟨Or.inr (eq_sub_of_add_eq h1.symm), h2⟩
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨Or.inl h1, h2⟩
    · exact ⟨Or.inr (by rw [h1, sub_add_cancel]), h2⟩

theorem no_odd (f : Fin 5 → Fin 4) (v : Fin 5) (h : f (v + 1) = f (v - 1)) (a : Fin 4) :
    ¬ Odd ((Finset.univ.filter (fun u => C5.Adj v u ∧ f u = a)).card) := by
  rw [nbr_filter]
  by_cases ha : f (v + 1) = a
  · have hb : f (v - 1) = a := h ▸ ha
    rw [Finset.filter_insert, if_pos ha, Finset.filter_singleton, if_pos hb,
      Finset.card_pair (pm_ne v)]
    decide
  · have hb : ¬ f (v - 1) = a := h ▸ ha
    rw [Finset.filter_insert, if_neg ha, Finset.filter_singleton, if_neg hb]
    simp

end OMA.P_arxiv_2212_06563

open OMA.P_arxiv_2212_06563 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_06563.main := by
  intro hC
  obtain ⟨f, hprop, hodd⟩ := hC (Fin 5) C5 mad_C5
  have hne : ∀ v : Fin 5, f (v + 1) ≠ f (v - 1) := by
    intro v h
    obtain ⟨a, ha⟩ := hodd v ⟨v + 1, adj_succ v⟩
    exact no_odd f v h a ha
  have hadj : ∀ v : Fin 5, f v ≠ f (v + 1) := fun v => hprop v (v + 1) (adj_succ v)
  have e01 : f 0 ≠ f 1 := hadj 0
  have e12 : f 1 ≠ f 2 := hadj 1
  have e23 : f 2 ≠ f 3 := hadj 2
  have e34 : f 3 ≠ f 4 := hadj 3
  have e40 : f 4 ≠ f 0 := hadj 4
  have e14 : f 1 ≠ f 4 := hne 0
  have e20 : f 2 ≠ f 0 := hne 1
  have e31 : f 3 ≠ f 1 := hne 2
  have e42 : f 4 ≠ f 2 := hne 3
  have e03 : f 0 ≠ f 3 := hne 4
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact absurd hij ‹_›
        | exact absurd hij.symm ‹_›
  have := Fintype.card_le_of_injective f hinj
  simp at this
