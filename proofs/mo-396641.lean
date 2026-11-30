import OMAStatements.S_mo_396641
import Mathlib

open scoped BigOperators

namespace OMA.P_mo_396641

open OMA.S_mo_396641

private def operation (n : ℕ) : MultilinearMap ℚ (fun _ : Fin n => ℚ × ℚ) (ℚ × ℚ) :=
  if n = 4 then
    (MultilinearMap.mkPiRing ℚ (Fin n) ((0, 1) : ℚ × ℚ)).compLinearMap
      (fun _ => LinearMap.fst ℚ ℚ ℚ)
  else 0

private theorem operation_fst (n : ℕ) (x : Fin n → ℚ × ℚ) :
    (operation n x).1 = 0 := by
  by_cases hn : n = 4 <;> simp [operation, hn, MultilinearMap.compLinearMap_apply]

private theorem operation_eq_zero_of_input (n : ℕ) (x : Fin n → ℚ × ℚ)
    (i : Fin n) (hi : (x i).1 = 0) : operation n x = 0 := by
  have hprod : (∏ j, (x j).1) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  by_cases hn : n = 4
  · simp [operation, hn, MultilinearMap.compLinearMap_apply, hprod]
  · simp [operation, hn]

private theorem operation_stasheff : stasheff operation := by
  intro n x
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => ?_
  refine smul_eq_zero_of_right _ ?_
  refine operation_eq_zero_of_input _ _ ⟨r.val, by omega⟩ ?_
  simp [insertOperation, operation_fst]

private theorem operation_four_ne_zero : operation 4 ≠ 0 := by
  intro h
  have hval := congrArg
    (fun f : MultilinearMap ℚ (fun _ : Fin 4 => ℚ × ℚ) (ℚ × ℚ) =>
      (f (fun _ => (1, 0))).2) h
  norm_num [operation, MultilinearMap.compLinearMap_apply] at hval

theorem exists_operations :
    ∃ (K : Type) (_ : Field K) (V : Type) (_ : AddCommGroup V) (_ : Module K V)
      (m : (n : ℕ) → MultilinearMap K (fun _ : Fin n => V) V),
      m 0 = 0 ∧ (∀ n, Odd n → m n = 0) ∧ stasheff m ∧
        ∃ n, 2 < n ∧ m n ≠ 0 := by
  refine ⟨ℚ, inferInstance, ℚ × ℚ, inferInstance, inferInstance, operation,
    by norm_num [operation], ?_, operation_stasheff, 4, by decide, operation_four_ne_zero⟩
  intro n hn
  have h : n ≠ 4 := by
    obtain ⟨i, hi⟩ := hn
    omega
  simp [operation, h]

end OMA.P_mo_396641

theorem OMA.solution : type_of% @OMA.S_mo_396641.main := by
  exact OMA.P_mo_396641.exists_operations
