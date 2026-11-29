import OMAStatements.S_mo_31174
import Mathlib

namespace OMA.P_mo_31174
noncomputable def g (s : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => by classical exact if n ∈ s then 1 else 0

theorem g_lt (s : Set ℕ) (n : ℕ) : g s n < 2 := by
  classical
  match n with
  | 0 => simp [g]
  | 1 => simp [g]
  | n + 2 => simp only [g]; split_ifs <;> omega

theorem g_g (s : Set ℕ) (n : ℕ) : g s (g s n) = g s n := by
  have h := g_lt s n
  generalize g s n = m at h ⊢
  interval_cases m <;> rfl

theorem gen {α : Type} (e : α ≃ ℕ) :
    ¬ Set.Countable {op : α → α → α | ∀ a b c, op (op a b) c = op a (op b c)} := by
  intro hc
  have hc' := hc.to_subtype
  let F : Set ℕ → {op : α → α → α | ∀ a b c, op (op a b) c = op a (op b c)} :=
    fun s => ⟨fun a _ => e.symm (g s (e a)), by
      intro a b c
      simp [g_g]⟩
  have hF : Function.Injective F := by
    intro s t hst
    ext n
    have h1 := congrArg (fun f : {op : α → α → α | ∀ a b c, op (op a b) c = op a (op b c)} => (f : α → α → α) (e.symm (n + 2)) (e.symm 0)) hst
    simp only [F, Equiv.apply_symm_apply] at h1
    have h2 := e.symm.injective h1
    classical
    simp only [g] at h2
    by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all
  have : Countable (Set ℕ) := hF.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

end OMA.P_mo_31174

theorem OMA.solution : type_of% @OMA.S_mo_31174.main :=
  ⟨OMA.P_mo_31174.gen (Equiv.refl ℕ), OMA.P_mo_31174.gen Equiv.pnatEquivNat⟩
