import OMAStatements.S_mo_242752
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_242752.main := by
  intro P _ _ _ ι _ _ A _ _
  let e : (P → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ P :=
    (WithLp.linearEquiv 2 ℝ (P → ℝ)).symm
  let vectors : ι → EuclideanSpace ℝ P :=
    fun i => WithLp.toLp 2 (S_mo_242752.indicatorVector (A i))
  have hli : LinearIndependent ℝ vectors ↔
      LinearIndependent ℝ (S_mo_242752.indicatorVector ∘ A) :=
    e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr e.injective)
  have hGram : Matrix.gram ℝ vectors =
      (S_mo_242752.intersectionMatrix A).map (fun z => (z : ℝ)) := by
    ext i j
    rw [Matrix.gram_apply, PiLp.inner_apply]
    change (∑ p : P, inner ℝ (S_mo_242752.indicatorVector (A i) p)
      (S_mo_242752.indicatorVector (A j) p)) = (((A i ∩ A j).card : ℤ) : ℝ)
    simp only [Real.inner_apply, Int.cast_natCast]
    calc
      _ = ∑ p : P, if p ∈ A i ∩ A j then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hi : p ∈ A i <;> by_cases hj : p ∈ A j <;>
          simp [S_mo_242752.indicatorVector, hi, hj]
      _ = _ := by rw [Finset.sum_boole, Finset.filter_univ_mem]
  rw [← hli, ← Matrix.det_gram_ne_zero_iff_linearIndependent, hGram, ← Int.cast_det]
  exact Int.cast_ne_zero
