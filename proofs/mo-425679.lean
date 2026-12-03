import OMAStatements.S_mo_425679
import Mathlib

open Filter Set
open scoped Topology

namespace OMA.P_mo_425679

open OMA.S_mo_425679

private theorem path_mem (ε : ℝ) (h₀ : 0 ≤ ε) (h₁ : ε < 1 / 12) :
    (p ε, q) ∈ deletedTriangle := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num [p] <;> linarith
  · rw [Fin.sum_univ_three]
    change 5 / 12 + (1 / 3 + ε) + (1 / 4 - ε) = 1
    ring
  · intro i
    fin_cases i <;> norm_num [q]
  · rw [Fin.sum_univ_three]
    change (1 / 4 : ℝ) + 1 / 3 + 5 / 12 = 1
    norm_num
  · intro heq
    have := congrFun heq (0 : Fin 3)
    norm_num [p, q] at this

private theorem beta_second_zero : beta (p 0, q) 1 = 0 := by
  norm_num [beta, p, q]

private theorem beta_second_pos (ε : ℝ) (hε : 0 < ε) :
    beta (p ε, q) 1 = (1 / 3 + ε) / (3 / 4 + ε) := by
  have h₀ : q 0 < p ε 0 := by norm_num [p, q]
  have h₁ : q 1 < p ε 1 := by norm_num [p, q] <;> linarith
  have h₂ : ¬ q 2 < p ε 2 := by
    change ¬ (5 / 12 : ℝ) < 1 / 4 - ε
    linarith
  simp only [beta, Fin.sum_univ_three, if_pos h₀, if_pos h₁, if_neg h₂, add_zero]
  simp [p] <;> ring

theorem discontinuity : ¬ ContinuousWithinAt beta deletedTriangle (p 0, q) := by
  intro hc
  have continuousPath : Continuous (fun ε : ℝ => (p ε, q)) := by
    apply Continuous.prodMk _ continuous_const
    apply continuous_pi
    intro i
    fin_cases i <;> simp [p] <;> fun_prop
  have smallPositive : Ioo (0 : ℝ) (1 / 12) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (by norm_num)
  have pathLimit : Tendsto (fun ε : ℝ => (p ε, q)) (𝓝[>] (0 : ℝ))
      (𝓝[deletedTriangle] (p 0, q)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨continuousPath.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [smallPositive] with ε hε
    exact path_mem ε hε.1.le hε.2
  have coordinateContinuous : Continuous (fun x : Fin 3 → ℝ => x 1) := continuous_apply 1
  have secondLimit : Tendsto (fun ε : ℝ => beta (p ε, q) 1) (𝓝[>] (0 : ℝ))
      (𝓝 (beta (p 0, q) 1)) :=
    coordinateContinuous.continuousAt.tendsto.comp (hc.tendsto.comp pathLimit)
  rw [beta_second_zero] at secondLimit
  have lowerBound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (1 / 3 : ℝ) ≤ beta (p ε, q) 1 := by
    filter_upwards [smallPositive] with ε hε
    rw [beta_second_pos ε hε.1]
    have denominatorPositive : (0 : ℝ) < 3 / 4 + ε := by linarith [hε.1]
    apply (le_div_iff₀ denominatorPositive).2
    linarith [hε.1]
  linarith [ge_of_tendsto secondLimit lowerBound]

end OMA.P_mo_425679

theorem OMA.solution : type_of% @OMA.S_mo_425679.main := by
  exact OMA.P_mo_425679.discontinuity
