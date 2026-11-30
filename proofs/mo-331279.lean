import OMAStatements.S_mo_331279
import Mathlib

namespace OMA.P_mo_331279

open OMA.S_mo_331279

/-- Laplace expansion of the determinant along the first row, as a computable function. -/
def dl : (n : ℕ) → (Fin n → Fin n → ℤ) → ℤ
  | 0, _ => 1
  | n + 1, M =>
    ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * M 0 j * dl n (fun i k => M i.succ (j.succAbove k))

theorem det_eq (n : ℕ) (M : Fin n → Fin n → ℤ) : Matrix.det (Matrix.of M) = dl n M := by
  induction n with
  | zero => simp [dl]
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    simp only [dl]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ih]
    rfl

/-- The formula with the determinant replaced by its Laplace expansion. -/
abbrev F2 (k a : ℕ) : Prop :=
  ∀ lam : Fin k → Fin (a + 1), (∀ i j, i ≤ j → lam i ≤ lam j) →
    (((Finset.univ.filter (fun mu : Fin k → Fin (a + 1) =>
        (∀ i j, i ≤ j → mu i ≤ mu j) ∧ ∀ i, mu i ≤ lam i)).card : ℕ) : ℤ) =
      dl k (fun i j : Fin k => ((bin ((lam i : ℕ) + 1) i j : ℕ) : ℤ))

theorem formula_of_F2 (k a : ℕ) (h : F2 k a) : Formula k a := by
  intro lam hlam
  rw [det_eq]
  exact h lam hlam

end OMA.P_mo_331279

theorem OMA.solution : type_of% @OMA.S_mo_331279.main := by
  intro k hk a ha
  simp only [Finset.mem_Icc] at hk
  simp only [Finset.mem_range] at ha
  apply OMA.P_mo_331279.formula_of_F2
  obtain ⟨h1, h2⟩ := hk
  interval_cases k <;> interval_cases a <;> decide +kernel
