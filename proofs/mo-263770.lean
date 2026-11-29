import OMAStatements.S_mo_263770
import Mathlib

open scoped Pointwise
open OMA.S_mo_263770

namespace OMA.P_mo_263770

variable {G : Type*} [Group G]

private theorem exists_shortest_word (B : Finset G)
    (hB : Subgroup.closure (B : Set G) = ⊤) (x : G) :
    ∃ w : List G, w.length = wordLength B x ∧ w.prod = x ∧
      ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B := by
  have hx : x ∈ Submonoid.closure ((B : Set G) ∪ (B : Set G)⁻¹) := by
    rw [← Subgroup.closure_toSubmonoid, hB]
    simp
  obtain ⟨w, hw, hwx⟩ := Submonoid.exists_list_of_mem_closure hx
  have hw' : ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B := by
    intro y hy
    exact hw y hy
  have hne : {n : ℕ | ∃ v : List G, v.length = n ∧ v.prod = x ∧
      ∀ y ∈ v, y ∈ B ∨ y⁻¹ ∈ B}.Nonempty :=
    ⟨w.length, w, rfl, hwx, hw'⟩
  exact csInf_mem hne

private def ball [DecidableEq G] (B : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => insert 1 ((B ∪ B⁻¹) * ball B n)

private theorem prod_mem_ball [DecidableEq G] (B : Finset G) (n : ℕ)
    (w : List G) (hlen : w.length ≤ n)
    (hw : ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B) : w.prod ∈ ball B n := by
  induction n generalizing w with
  | zero =>
    have hw0 : w.length = 0 := Nat.eq_zero_of_le_zero hlen
    simp [List.length_eq_zero_iff.mp hw0, ball]
  | succ n ih =>
    cases w with
    | nil => simp [ball]
    | cons y w =>
      have hy : y ∈ B ∪ B⁻¹ := by
        simpa using hw y (by simp)
      have htail : w.prod ∈ ball B n :=
        ih w (Nat.le_of_succ_le_succ hlen) (fun z hz => hw z (by simp [hz]))
      rw [List.prod_cons, ball]
      exact Finset.mem_insert_of_mem (Finset.mem_mul.mpr ⟨y, hy, w.prod, htail, rfl⟩)

theorem bound (G : Type*) [Group G] (B : Finset G)
    (hB : Subgroup.closure (B : Set G) = ⊤) :
    ∃ f : ℕ → ℕ, ∀ B' : Finset G, Subgroup.closure (B' : Set G) = ⊤ →
      ∀ b ∈ B, wordLength B' b ≤ f (∑ x ∈ B', wordLength B x) := by
  classical
  refine ⟨fun n => (ball B n).powerset.sup (fun A => B.sup (wordLength A)), ?_⟩
  intro B' _ b hb
  have hsub : B' ⊆ ball B (∑ x ∈ B', wordLength B x) := by
    intro x hx
    obtain ⟨w, hwlen, hprod, hw⟩ := exists_shortest_word B hB x
    rw [← hprod]
    apply prod_mem_ball
    · rw [hwlen]
      exact Finset.single_le_sum (f := wordLength B) (fun y _ => Nat.zero_le _) hx
    · exact hw
  exact (Finset.le_sup (f := wordLength B') hb).trans
    (Finset.le_sup (f := fun A => B.sup (wordLength A)) (Finset.mem_powerset.mpr hsub))

end OMA.P_mo_263770

theorem OMA.solution : type_of% @OMA.S_mo_263770.main := by
  exact OMA.P_mo_263770.bound
