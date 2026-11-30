import OMAStatements.S_mo_133449
import Mathlib

namespace OMA.P_mo_133449

open OMA.S_mo_133449

theorem sum_lemma (k : ℕ) : ∀ n : ℕ,
    (∑ m ∈ Finset.range (n + 1), (Nat.stirlingFirst m k : ℚ) / (Nat.factorial m : ℚ)) =
      (Nat.stirlingFirst (n + 1) (k + 1) : ℚ) / (Nat.factorial n : ℚ) := by
  intro n
  induction n with
  | zero =>
    simp [Nat.stirlingFirst_succ_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.stirlingFirst_succ_succ (n + 1) k,
      Nat.factorial_succ]
    have h1 : (Nat.factorial n : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp

theorem all_n (k : ℕ) : ∀ n : ℕ,
    P n k = (Nat.stirlingFirst n k : ℚ) / (Nat.factorial n : ℚ) := by
  induction k with
  | zero =>
    intro n
    cases n with
    | zero => simp [P]
    | succ n => simp [P]
  | succ k ih =>
    intro n
    cases n with
    | zero => simp [P]
    | succ n =>
      have hs : (∑ m ∈ Finset.range (n + 1), P m k) =
          ∑ m ∈ Finset.range (n + 1), (Nat.stirlingFirst m k : ℚ) / (Nat.factorial m : ℚ) :=
        Finset.sum_congr rfl (fun m _ => ih m)
      have hP : P (n + 1) (k + 1) = (∑ m ∈ Finset.range (n + 1), P m k) / (n + 1) := rfl
      rw [hP, hs, sum_lemma k n, Nat.factorial_succ]
      have h1 : (Nat.factorial n : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp

end OMA.P_mo_133449

theorem OMA.solution : type_of% @OMA.S_mo_133449.main := by
  intro n k _
  exact OMA.P_mo_133449.all_n k n
