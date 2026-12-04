import OMAStatements.S_mo_50572
import Mathlib

namespace OMA.P_mo_50572

open OMA.S_mo_50572

-- Vertex 0 sends equal mass to switch 1 and target 3. The second switch is 2.
private def edges : Fin 4 → Finset (Fin 4) :=
  ![{1, 3}, {1, 2}, {1, 3}, {3}]

private noncomputable def weights : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1 / 2, 0, 1 / 2], ![0, 1 / 2, 1 / 2, 0],
    ![0, 1 / 2, 0, 1 / 2], ![0, 0, 0, 1]]

private def next (x : Fin 4) (b : Bool) : Fin 4 :=
  if b then (if x = 1 then 2 else 3) else 1

private noncomputable def graph : SwitchGraph (Fin 4) where
  edges := edges
  weights := weights
  switches := {1, 2}
  next := next
  target := 3
  weights_nonneg := by
    intro x y
    have half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
    fin_cases x <;> fin_cases y <;>
      first | exact le_rfl | exact half_nonneg | exact zero_le_one
  weights_zero := by
    intro x y h
    fin_cases x <;> fin_cases y <;>
      first | rfl | exact (h (by decide)).elim
  weights_sum := by
    intro x
    fin_cases x <;> rw [Fin.sum_univ_four] <;> first
    | change (0 : ℝ) + 1 / 2 + 0 + 1 / 2 = 1; norm_num
    | change (0 : ℝ) + 1 / 2 + 1 / 2 + 0 = 1; norm_num
    | change (0 : ℝ) + 0 + 0 + 1 = 1; norm_num
  target_edges := rfl
  target_not_switch := by decide
  switch_edges := by
    intro x hx
    fin_cases x
    · exact ((by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))) hx).elim
    · decide
    · decide
    · exact ((by decide : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))) hx).elim

private theorem connected (x : Fin 4) :
    Relation.ReflTransGen (fun a b => b ∈ graph.edges a) 0 x ∧
    Relation.ReflTransGen (fun a b => b ∈ graph.edges a) x graph.target := by
  have h01 : (1 : Fin 4) ∈ graph.edges 0 := by decide
  have h03 : (3 : Fin 4) ∈ graph.edges 0 := by decide
  have h12 : (2 : Fin 4) ∈ graph.edges 1 := by decide
  have h23 : (3 : Fin 4) ∈ graph.edges 2 := by decide
  fin_cases x
  · exact ⟨.refl, .single h03⟩
  · exact ⟨.single h01, .tail (.single h12) h23⟩
  · exact ⟨.tail (.single h01) h12, .single h23⟩
  · exact ⟨.single h03, .refl⟩

private theorem hit_target (p : Policy (Fin 4)) (n : ℕ) :
    hitWithin graph p n 3 = 1 := by
  cases n <;> rw [hitWithin, if_pos (show (3 : Fin 4) = graph.target from rfl)]

private theorem hit_zero (p : Policy (Fin 4)) (x : Fin 4) (hx : x ≠ 3) :
    hitWithin graph p 0 x = 0 := by
  rw [hitWithin, if_neg (show x ≠ graph.target from hx)]

private theorem hit_start (p : Policy (Fin 4)) (n : ℕ) :
    hitWithin graph p (n + 1) 0 = (hitWithin graph p n 1 + 1) / 2 := by
  rw [hitWithin, if_neg (by decide : (0 : Fin 4) ≠ graph.target),
    if_neg (by decide : (0 : Fin 4) ∉ graph.switches), Fin.sum_univ_four, hit_target]
  change 0 * _ + (1 / 2) * _ + 0 * _ + (1 / 2) * 1 = _
  ring

private theorem hit_first (p : Policy (Fin 4)) (n : ℕ) :
    hitWithin graph p (n + 1) 1 =
      (1 - (p 1 : ℝ)) * hitWithin graph p n 1 + (p 1 : ℝ) * hitWithin graph p n 2 := by
  rw [hitWithin, if_neg (by decide : (1 : Fin 4) ≠ graph.target),
    if_pos (by decide : (1 : Fin 4) ∈ graph.switches)] <;> rfl

private theorem hit_second (p : Policy (Fin 4)) (n : ℕ) :
    hitWithin graph p (n + 1) 2 = (1 - (p 2 : ℝ)) * hitWithin graph p n 1 + (p 2 : ℝ) := by
  rw [hitWithin, if_neg (by decide : (2 : Fin 4) ≠ graph.target),
    if_pos (by decide : (2 : Fin 4) ∈ graph.switches)]
  change (1 - (p 2 : ℝ)) * hitWithin graph p n 1 +
    (p 2 : ℝ) * hitWithin graph p n 3 = _
  rw [hit_target, mul_one]

private theorem blocked (p : Policy (Fin 4)) (h : (p 1 : ℝ) = 0 ∨ (p 2 : ℝ) = 0) (n : ℕ) :
    hitWithin graph p n 1 = 0 := by
  rcases h with h | h
  · induction n with
    | zero => exact hit_zero p 1 (by decide)
    | succ n ih => simp [hit_first, h, ih]
  · have both (k : ℕ) : hitWithin graph p k 1 = 0 ∧ hitWithin graph p k 2 = 0 := by
      induction k with
      | zero => exact ⟨hit_zero p 1 (by decide), hit_zero p 2 (by decide)⟩
      | succ k ih => simp [hit_first, hit_second, h, ih.1, ih.2]
    exact (both n).1

private theorem reach_half (p : Policy (Fin 4)) (h : (p 1 : ℝ) = 0 ∨ (p 2 : ℝ) = 0) :
    reach graph p 0 = 1 / 2 := by
  have upper (n : ℕ) : hitWithin graph p n 0 ≤ 1 / 2 := by
    cases n with
    | zero => rw [hit_zero p 0 (by decide)]; norm_num
    | succ n => rw [hit_start, blocked p h n, zero_add] <;> exact le_rfl
  have at_one : hitWithin graph p 1 0 = 1 / 2 := by
    rw [hit_start p 0, blocked p h 0, zero_add]
  unfold reach
  refine le_antisymm (ciSup_le upper) ?_
  rw [← at_one]
  exact le_ciSup ⟨1 / 2, Set.forall_mem_range.2 upper⟩ 1

private noncomputable def stay : Policy (Fin 4) := fun _ => ⟨0, by constructor <;> norm_num⟩
private noncomputable def go : Policy (Fin 4) := fun _ => ⟨1, by constructor <;> norm_num⟩

private theorem reach_one : reach graph go 0 = 1 := by
  have second (n : ℕ) : hitWithin graph go (n + 1) 2 = 1 := by
    rw [hit_second]
    norm_num [go]
  have first (n : ℕ) : hitWithin graph go (n + 2) 1 = 1 := by
    change hitWithin graph go ((n + 1) + 1) 1 = 1
    rw [hit_first, second]
    norm_num [go]
  have at_three (n : ℕ) : hitWithin graph go (n + 3) 0 = 1 := by
    change hitWithin graph go ((n + 2) + 1) 0 = 1
    rw [hit_start, first]
    norm_num
  have upper (n : ℕ) : hitWithin graph go n 0 ≤ 1 := by
    cases n with
    | zero => rw [hit_zero go 0 (by decide)]; norm_num
    | succ n =>
      cases n with
      | zero => rw [hit_start go 0, hit_zero go 1 (by decide)]; norm_num
      | succ n =>
        cases n with
        | zero =>
          rw [hit_start go 1, hit_first go 0, hit_zero go 1 (by decide),
            hit_zero go 2 (by decide)]
          norm_num
        | succ n => exact le_of_eq (at_three n)
  unfold reach
  refine le_antisymm (ciSup_le upper) ?_
  rw [← at_three 0]
  exact le_ciSup ⟨1, Set.forall_mem_range.2 upper⟩ 3

end OMA.P_mo_50572

open OMA.S_mo_50572 OMA.P_mo_50572

theorem OMA.solution : type_of% @OMA.S_mo_50572.main := by
  refine ⟨Fin 4, inferInstance, inferInstance, graph, 0, connected, stay, go, ?_, ?_⟩
  · intro x hx p h
    have hlocal : (p 1 : ℝ) = 0 ∨ (p 2 : ℝ) = 0 := by
      by_cases e : x = 1
      · right
        have h2 := h 2 (by decide) (by rw [e]; decide)
        exact congrArg Subtype.val h2
      · left
        have h1 := h 1 (by decide) (Ne.symm e)
        exact congrArg Subtype.val h1
    rw [reach_half p hlocal, reach_half stay (Or.inl rfl)]
  · rw [reach_half stay (Or.inl rfl), reach_one]
    norm_num
