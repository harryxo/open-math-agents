import OMAStatements.S_mo_450256
import Mathlib

namespace OMA.P_mo_450256

open OMA.S_mo_450256

variable {m : ℕ} {arity : Fin m → ℕ}

private def push (v : Fin m) (i : Fin (arity v)) (x : State m) : State m :=
  Function.update x v (i.val + arity v * x v)

private def pop (arity : Fin m → ℕ) (v : Fin m) (x : State m) : State m :=
  Function.update x v (x v / arity v)

private def digit (positive : ∀ v, 0 < arity v) (v : Fin m) (x : State m) : Fin (arity v) :=
  ⟨x v % arity v, Nat.mod_lt _ (positive v)⟩

private theorem push_mod (v : Fin m) (i : Fin (arity v)) (x : State m) :
    (push v i x) v % arity v = i.val := by
  simp [push, Nat.mod_eq_of_lt i.isLt]

private theorem pop_push (positive : ∀ v, 0 < arity v) (v : Fin m)
    (i : Fin (arity v)) (x : State m) : pop arity v (push v i x) = x := by
  funext w
  by_cases hw : w = v
  · subst w
    simp [pop, push, Nat.add_mul_div_left _ _ (positive v), Nat.div_eq_of_lt i.isLt]
  · simp [pop, push, Function.update_of_ne hw]

private theorem push_pop (positive : ∀ v, 0 < arity v) (v : Fin m) (x : State m) :
    push v (digit positive v x) (pop arity v x) = x := by
  funext w
  by_cases hw : w = v
  · subst w
    simp [push, digit, pop, Nat.mod_add_div]
  · simp [push, pop, Function.update_of_ne hw]

private theorem pop_push_other {v w : Fin m} (h : v ≠ w)
    (i : Fin (arity v)) (x : State m) :
    pop arity w (push v i x) = push v i (pop arity w x) := by
  simp only [pop, push, Function.update_of_ne h, Function.update_of_ne h.symm]
  exact Function.update_comm h _ _ _

private theorem push_comm {v w : Fin m} (h : v ≠ w)
    (i : Fin (arity v)) (j : Fin (arity w)) (x : State m) :
    push w j (push v i x) = push v i (push w j x) := by
  simp only [push, Function.update_of_ne h, Function.update_of_ne h.symm]
  exact Function.update_comm h _ _ _

theorem equations (m : ℕ) (arity : Fin m → ℕ) (positive : ∀ v, 0 < arity v) :
    ∃ (C D : (v : Fin m) → Fin (arity v) → SetRel (State m) (State m)),
      (∀ v i j, i ≠ j → (C v i).comp (D v j) = ∅) ∧
      (∀ v i, (C v i).comp (D v i) = SetRel.id) ∧
      (∀ v, (⋃ i, (D v i).comp (C v i)) = SetRel.id) ∧
      ∀ v w, v ≠ w → ∀ i j, (C v i).comp (D w j) = (D w j).comp (C v i) := by
  refine ⟨fun v i => Function.graph (push v i), fun v i => (Function.graph (push v i)).inv,
    ?_, ?_, ?_, ?_⟩
  · intro v i j hij
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨a, b⟩ ⟨c, ha, hb⟩
    change push v i a = c at ha
    change push v j b = c at hb
    apply hij
    apply Fin.ext
    have heq := congrArg (fun s : State m => s v % arity v) (ha.trans hb.symm)
    simpa only [push_mod] using heq
  · intro v i
    apply Set.ext
    rintro ⟨a, b⟩
    change (∃ c, push v i a = c ∧ push v i b = c) ↔ a = b
    constructor
    · rintro ⟨c, ha, hb⟩
      have heq := congrArg (pop arity v) (ha.trans hb.symm)
      simpa only [pop_push positive] using heq
    · rintro rfl
      exact ⟨push v i a, rfl, rfl⟩
  · intro v
    apply Set.ext
    rintro ⟨a, b⟩
    rw [Set.mem_iUnion]
    change (∃ i, ∃ c, push v i c = a ∧ push v i c = b) ↔ a = b
    constructor
    · rintro ⟨i, c, ha, hb⟩
      exact ha.symm.trans hb
    · rintro rfl
      exact ⟨digit positive v a, pop arity v a, push_pop positive v a, push_pop positive v a⟩
  · intro v w hvw i j
    apply Set.ext
    rintro ⟨a, b⟩
    change (∃ c, push v i a = c ∧ push w j b = c) ↔
      (∃ c, push w j c = a ∧ push v i c = b)
    constructor
    · rintro ⟨c, ha, hb⟩
      have heq := ha.trans hb.symm
      have hj : digit positive w a = j := by
        apply Fin.ext
        have h := congrArg (fun s : State m => s w % arity w) heq
        change (push v i a) w % arity w = (push w j b) w % arity w at h
        rw [push_mod] at h
        simpa only [digit, push, Function.update_of_ne hvw.symm] using h
      refine ⟨pop arity w a, ?_, ?_⟩
      · rw [← hj]
        exact push_pop positive w a
      · have h := congrArg (pop arity w) heq
        simpa only [pop_push_other hvw, pop_push positive] using h
    · rintro ⟨c, ha, hb⟩
      refine ⟨push v i a, rfl, ?_⟩
      rw [← ha, ← hb]
      exact push_comm hvw i j c

end OMA.P_mo_450256

theorem OMA.solution : type_of% @OMA.S_mo_450256.main := by
  exact OMA.P_mo_450256.equations
