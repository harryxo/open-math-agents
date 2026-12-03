import OMAStatements.S_arxiv_2609_30853
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e he_nonneg he_initial he_step n
  have he_small : e 0 ≤ (1 / 8 : ℝ) := he_initial.trans (by norm_num)
  suffices h : e n ≤ (1 / 8 : ℝ) ∧ e n ≤ (1 / 2 : ℝ)^n * e 0 from h.2
  induction n with
  | zero => exact ⟨he_small, by simp⟩
  | succ n ih =>
    have hhalf : e (n + 1) ≤ (1 / 2 : ℝ) * e n := by
      refine (he_step n).trans ?_
      have hmul := mul_le_mul_of_nonneg_right ih.1 (he_nonneg n)
      nlinarith only [hmul]
    constructor
    · linarith only [hhalf, ih.1]
    · calc
        e (n + 1) ≤ (1 / 2 : ℝ) * e n := hhalf
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ)^n * e 0) :=
          mul_le_mul_of_nonneg_left ih.2 (by norm_num)
        _ = (1 / 2 : ℝ)^(n + 1) * e 0 := by rw [pow_succ']; ring
