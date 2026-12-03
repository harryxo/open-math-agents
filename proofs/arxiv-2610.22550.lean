import OMAStatements.S_arxiv_2610_22550
import Mathlib

open OMA.S_arxiv_2610_22550

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550.main := by
  intro ι inst w x t hmass
  let m := mean w x
  let y : ι → ℝ := fun i => m + t * (x i - m)
  have hcenter : (∑ i, w i * (x i - m)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hmass, one_mul]
    exact sub_self m
  have hmean : mean w y = m := by
    change (∑ i, w i * y i) = m
    calc
      _ = ∑ i, (w i * m + t * (w i * (x i - m))) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [y]
        ring
      _ = m := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          hmass, hcenter, one_mul, mul_zero, add_zero]
  change variance w y = t^2 * variance w x
  unfold variance
  rw [hmean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change w i * (y i - m)^2 = t^2 * (w i * (x i - m)^2)
  dsimp [y]
  ring
