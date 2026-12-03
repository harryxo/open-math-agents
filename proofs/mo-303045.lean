import OMAStatements.S_mo_303045
import Mathlib

namespace OMA.P_mo_303045

open OMA.S_mo_303045

variable {α : Type} {arity : α → ℕ}

private def termWeight (w : α → ℤ) : Term arity → ℤ
  | .var _ => 0
  | .agent a args => w a + ∑ i, termWeight w (args i)

private def configWeight (w : α → ℤ) (c : Config arity) : ℤ :=
  (c.interface.map (termWeight w)).sum +
    (c.equations.map (fun e => termWeight w e.1 + termWeight w e.2)).sum

private theorem rename_weight (w : α → ℤ) (ρ : ℕ → ℕ) (t : Term arity) :
    termWeight w (t.rename ρ) = termWeight w t := by
  induction t with
  | var => rfl
  | agent a args ih => simp [Term.rename, termWeight, ih]

private theorem subst_weight (w : α → ℤ) {x : ℕ} {u t t' : Term arity}
    (h : Term.SubstOnce x u t t') : termWeight w t' = termWeight w t + termWeight w u := by
  induction h with
  | here => simp [termWeight]
  | @down a args i t h ih =>
    have hu (j : Fin (arity a)) : termWeight w (Function.update args i t j) =
        Function.update (fun j => termWeight w (args j)) i (termWeight w t) j := by
      by_cases he : j = i
      · subst j
        simp
      · simp [Function.update_of_ne he]
    simp only [termWeight]
    simp_rw [hu]
    rw [Finset.sum_update_of_mem (Finset.mem_univ i),
      Fintype.sum_eq_sum_compl_add i (fun j => termWeight w (args j)), ih]
    abel

private theorem move_weight (w : α → ℤ) {S : System arity}
    (hw : ∀ a b (p : Pattern a b arity), S.rule a b = some p →
      (∑ i, termWeight w (p.left i)) + (∑ i, termWeight w (p.right i)) ≤ w a + w b)
    {c d : Config arity} (h : Move S c d) : configWeight w d ≤ configWeight w c := by
  cases h with
  | permute hp =>
    simp only [configWeight]
    rw [(hp.map _).sum_eq]
  | flipEq => simp [configWeight, add_comm]
  | rename => simp [configWeight, Config.rename, List.map_map, Function.comp_def, rename_weight]
  | collect hs =>
    simp [configWeight, subst_weight w hs, termWeight]
    omega
  | indirect hs =>
    simp [configWeight, subst_weight w hs, termWeight]
    omega
  | @interact I E a b args args' p hr ρ fresh =>
    have hp := hw a b p hr
    simp only [configWeight, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      List.map_ofFn, List.sum_ofFn, Function.comp_apply, rename_weight,
      termWeight, Finset.sum_add_distrib]
    omega

private theorem reaches_weight (w : α → ℤ) {S : System arity}
    (hw : ∀ a b (p : Pattern a b arity), S.rule a b = some p →
      (∑ i, termWeight w (p.left i)) + (∑ i, termWeight w (p.right i)) ≤ w a + w b)
    {c d : Config arity} (h : Reaches S c d) : configWeight w d ≤ configWeight w c := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact (move_weight w hw hs.1).trans ih

private def ar (a : Fin 3) : ℕ := if a = 2 then 0 else 1

private abbrev x : Term ar := .var 0
private abbrev y : Term ar := .var 1
private def marker : Term ar := .agent 2 Fin.elim0

private theorem marker_names (k : ℕ) : marker.names k = 0 := by
  change (∑ i : Fin 0, (Fin.elim0 i : Term ar).names k) = 0
  simp

private theorem marker_rename (ρ : ℕ → ℕ) : marker.rename ρ = marker := by
  change (Term.agent 2 (fun i : Fin (ar 2) => (Fin.elim0 i : Term ar).rename ρ) : Term ar) =
    Term.agent 2 Fin.elim0
  congr 1
  funext i
  exact Fin.elim0 i

private theorem marker_weight (w : Fin 3 → ℤ) : termWeight w marker = w 2 := by
  change w 2 + (∑ i : Fin 0, termWeight w (Fin.elim0 i)) = w 2
  simp

private def table (a b : Fin 3) : Option (Pattern a b ar) :=
  if a = b ∧ a ≠ 2 then some ⟨fun _ => marker, fun _ => marker⟩ else none

private def system : System ar where
  rule := table
  uniqueOrientation a b hab _ := by simp [table, hab.symm]
  linear a b p hp k := by
    unfold table at hp
    split at hp
    · cases hp
      left
      simp [Pattern.names, marker_names]
    · cases hp

private def leftStart : Config ar :=
  ⟨[x, y], [(.agent 0 (fun _ => x), .agent 0 (fun _ => y))]⟩
private def rightStart : Config ar :=
  ⟨[x, y], [(.agent 1 (fun _ => x), .agent 1 (fun _ => y))]⟩
private def common : Config ar := ⟨[x, y], [(x, marker), (y, marker)]⟩

private theorem left_linear : leftStart.Linear := by
  intro k
  change ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)) +
    ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)) ≤ 2
  split_ifs <;> omega

private theorem right_linear : rightStart.Linear := by
  intro k
  change ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)) +
    ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)) ≤ 2
  split_ifs <;> omega

private theorem common_linear : common.Linear := by
  intro k
  simp [Config.names, common, marker_names, Term.names]
  split_ifs <;> omega

private theorem left_step : Move system leftStart common := by
  have h : system.rule 0 0 = some ⟨fun _ => marker, fun _ => marker⟩ := rfl
  have hstep := Move.interact (I := [x, y]) (E := []) (args := fun _ => x) (args' := fun _ => y)
    h (Equiv.refl ℕ) (by simp [Pattern.names, marker_names])
  simpa only [Pattern.left, Pattern.right, marker_rename] using! hstep

private theorem right_step : Move system rightStart common := by
  have h : system.rule 1 1 = some ⟨fun _ => marker, fun _ => marker⟩ := rfl
  have hstep := Move.interact (I := [x, y]) (E := []) (args := fun _ => x) (args' := fun _ => y)
    h (Equiv.refl ℕ) (by simp [Pattern.names, marker_names])
  simpa only [Pattern.left, Pattern.right, marker_rename] using! hstep

private def leftWeight (a : Fin 3) : ℤ := if a = 0 then 1 else 0
private def rightWeight (a : Fin 3) : ℤ := if a = 1 then 1 else 0
private def negWeight (_ : Fin 3) : ℤ := -1

private theorem valid_weight (w : Fin 3 → ℤ) (h₀ : w 2 ≤ w 0) (h₁ : w 2 ≤ w 1)
    (a b : Fin 3) (p : Pattern a b ar) (h : system.rule a b = some p) :
    (∑ i, termWeight w (p.left i)) + (∑ i, termWeight w (p.right i)) ≤ w a + w b := by
  change table a b = some p at h
  unfold table at h
  split at h
  · rename_i hab
    obtain ⟨rfl, ha⟩ := hab
    cases h
    change (∑ _ : Fin (ar a), termWeight w marker) + (∑ _ : Fin (ar a), termWeight w marker) ≤
      w a + w a
    have hval : w 2 ≤ w a := by
      fin_cases a
      · exact h₀
      · exact h₁
      · exact (ha rfl).elim
    have hc : (Finset.univ : Finset (Fin (ar a))).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fin]
      simp [ar, ha]
    simp only [marker_weight, Finset.sum_const, hc, one_nsmul]
    exact add_le_add hval hval
  · cases h

private theorem list_balance {β : Type} (l : List β) (f g h : β → ℤ)
    (hle : ∀ x, f x + g x + h x ≤ 0) : (l.map f).sum + (l.map g).sum + (l.map h).sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hle t]

private theorem term_balance (t : Term ar) :
    termWeight leftWeight t + termWeight rightWeight t + termWeight negWeight t ≤ 0 := by
  induction t with
  | var => simp [termWeight]
  | agent a args ih =>
    have hsum : (∑ i, (termWeight leftWeight (args i) + termWeight rightWeight (args i) +
        termWeight negWeight (args i))) ≤ 0 := Finset.sum_nonpos (fun i _ => ih i)
    have ha : leftWeight a + rightWeight a + negWeight a ≤ 0 := by
      fin_cases a <;> decide
    simp only [Finset.sum_add_distrib] at hsum
    simp only [termWeight]
    linarith

private theorem config_balance (d : Config ar) :
    configWeight leftWeight d + configWeight rightWeight d + configWeight negWeight d ≤ 0 := by
  have hi := list_balance d.interface (termWeight leftWeight) (termWeight rightWeight)
    (termWeight negWeight) term_balance
  have he := list_balance d.equations (fun e => termWeight leftWeight e.1 + termWeight leftWeight e.2)
    (fun e => termWeight rightWeight e.1 + termWeight rightWeight e.2)
    (fun e => termWeight negWeight e.1 + termWeight negWeight e.2)
    (fun e => by linarith [term_balance e.1, term_balance e.2])
  unfold configWeight
  linarith

private theorem no_predecessor :
    ¬ ∃ d : Config ar, d.Linear ∧ Reaches system d leftStart ∧ Reaches system d rightStart := by
  rintro ⟨d, _, hl, hr⟩
  have hL := reaches_weight leftWeight (valid_weight leftWeight (by decide) (by decide)) hl
  have hR := reaches_weight rightWeight (valid_weight rightWeight (by decide) (by decide)) hr
  have hT := reaches_weight negWeight (valid_weight negWeight (by decide) (by decide)) hl
  change 2 ≤ configWeight leftWeight d at hL
  change 2 ≤ configWeight rightWeight d at hR
  change -2 ≤ configWeight negWeight d at hT
  linarith [config_balance d]

private theorem witness : ∃ (n : ℕ) (arity : Fin n → ℕ) (S : System arity) (c₁ c₂ c : Config arity),
    c₁.Linear ∧ c₂.Linear ∧ c.Linear ∧ Reaches S c₁ c ∧ Reaches S c₂ c ∧
      ¬ ∃ d : Config arity, d.Linear ∧ Reaches S d c₁ ∧ Reaches S d c₂ :=
  ⟨3, ar, system, leftStart, rightStart, common, left_linear, right_linear, common_linear,
    Relation.ReflTransGen.single ⟨left_step, left_linear, common_linear⟩,
    Relation.ReflTransGen.single ⟨right_step, right_linear, common_linear⟩, no_predecessor⟩

end OMA.P_mo_303045

theorem OMA.solution : type_of% @OMA.S_mo_303045.main := OMA.P_mo_303045.witness
