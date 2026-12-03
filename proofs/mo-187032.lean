import OMAStatements.S_mo_187032
import Mathlib

namespace OMA.P_mo_187032

open OMA.S_mo_187032 MeasureTheory Set

private noncomputable def atom (x : unitInterval) : SignedMeasure unitInterval :=
  VectorMeasure.dirac x 1

private def massAtZero (μ : SignedMeasure unitInterval) : ℝ :=
  cumulative μ 0

/-- The atom at a variable point depends continuously on that point in the weak-star topology. -/
private theorem continuous_atom :
    @Continuous _ _ inferInstance weakStar atom := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  have pairing (x : unitInterval) : (∫ᵛ t, f t ∂<•atom x) = f x := by
    rw [atom, VectorMeasure.integral_dirac]
    exact one_mul _
  simpa only [Function.comp_apply, pairing] using f.continuous

private theorem atom_massAtZero (x : unitInterval) :
    massAtZero (atom x) = if x ∈ Iic (0 : unitInterval) then 1 else 0 := by
  classical
  by_cases hx : x ∈ Iic (0 : unitInterval)
  · rw [if_pos hx]
    exact VectorMeasure.dirac_apply_of_mem measurableSet_Iic hx
  · rw [if_neg hx]
    exact VectorMeasure.dirac_apply_of_notMem hx

/-- Endpoint mass from the counterexample proposed in the desk note by @masmt555.
It is invariant under all admissible time changes. On point masses it jumps from 1 to 0. -/
theorem disproof : ¬ (∀ (Λ : Set C(unitInterval, unitInterval)),
    (∀ u ∈ Λ, IsTimeChange u) → ∀ ξ : SignedMeasure unitInterval → ℝ,
    TimeChangeCondition Λ ξ → @Continuous _ _ weakStar inferInstance ξ) := by
  intro h
  let Λ : Set C(unitInterval, unitInterval) := {u | IsTimeChange u}
  have ht : TimeChangeCondition Λ massAtZero := by
    intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro u hu _ μ ν hμν
    have hzero := hμν 0
    have hu0 : u 0 = 0 := hu.2.1
    rw [hu0] at hzero
    change |cumulative μ 0 - cumulative ν 0| ≤ ε
    rw [hzero, sub_self, abs_zero]
    exact le_of_lt hε
  letI : TopologicalSpace (SignedMeasure unitInterval) := weakStar
  have hc : Continuous (massAtZero ∘ atom) :=
    (h Λ (fun _ hu => hu) massAtZero ht).comp continuous_atom
  classical
  have hzero : (massAtZero ∘ atom) 0 = 1 := by
    simp [Function.comp_apply, atom_massAtZero]
  have hone : (massAtZero ∘ atom) 1 = 0 := by
    have hnot : (1 : unitInterval) ∉ Iic 0 := by
      change ¬ (1 : ℝ) ≤ 0
      norm_num
    simp [Function.comp_apply, atom_massAtZero, hnot]
  obtain ⟨x, hx⟩ := intermediate_value_univ 1 0 hc
    (show (1 / 2 : ℝ) ∈ Icc ((massAtZero ∘ atom) 1) ((massAtZero ∘ atom) 0) by
      rw [hone, hzero]
      norm_num)
  change massAtZero (atom x) = 1 / 2 at hx
  rw [atom_massAtZero] at hx
  split at hx <;> norm_num at hx

end OMA.P_mo_187032

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187032.main) := by
  exact OMA.P_mo_187032.disproof
