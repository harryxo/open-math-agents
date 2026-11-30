import OMAStatements.S_mo_207370
import Mathlib

open OMA.S_mo_207370
open MeasureTheory Set

namespace OMA.P_mo_207370

private theorem solution_value {I : Set ℝ} (hI : Convex ℝ I) {k : ℝ → ℝ → ℝ}
    (hk : ∀ y ∈ I, AntitoneOn (fun x => k x y) I)
    {G F : ℝ → ℝ} (hG : Monotone G) (hF : IsSolution I k G F) :
    EqOn F (fun _ => G 0) I := by
  obtain ⟨hdiff, hnonneg, hint, hEquation⟩ := hF
  have hMeas : NullMeasurableSet I (volume : Measure ℝ) := hI.nullMeasurableSet (μ := volume)
  have hIncreasing : MonotoneOn F I :=
    monotoneOn_of_deriv_nonneg hI hdiff.continuousOn (hdiff.mono interior_subset)
      (fun x hx => by
        rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
        exact hnonneg x (interior_subset hx))
  have hDecreasing : AntitoneOn F I := by
    intro x hx z hz hxz
    rw [hEquation z hz, hEquation x hx]
    apply hG
    apply setIntegral_mono_on₀ (hint z hz) (hint x hx) hMeas
    intro y hy
    exact mul_le_mul_of_nonneg_right (hk y hy hx hz hxz) (hnonneg y hy)
  have hConst (x z : ℝ) (hx : x ∈ I) (hz : z ∈ I) : F x = F z := by
    rcases le_total x z with h | h
    · exact le_antisymm (hIncreasing hx hz h) (hDecreasing hx hz h)
    · exact le_antisymm (hDecreasing hz hx h) (hIncreasing hz hx h)
  intro x hx
  have hZero : EqOn (fun y => k x y * derivWithin F I y) (fun _ => 0) I := by
    intro y hy
    have hEq : EqOn (fun _ => F x) F I :=
      fun z hz => hConst x z hx hz
    have hDeriv := derivWithin_congr hEq (hEq hy)
    simp [← hDeriv]
  rw [hEquation x hx, setIntegral_congr_fun₀ hMeas hZero, integral_zero]

end OMA.P_mo_207370

open OMA.P_mo_207370

theorem OMA.solution : type_of% @OMA.S_mo_207370.main := by
  intro I hI k G _ _ hk _ _ hG _ F₁ F₂ h₁ h₂ x hx
  have hAnti (y : ℝ) (hy : y ∈ I) : AntitoneOn (fun x => k x y) I := by
    obtain ⟨hdiff, hnegative⟩ := hk y hy
    refine antitoneOn_of_deriv_nonpos hI hdiff.continuousOn (hdiff.mono interior_subset) ?_
    intro z hz
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz)]
    exact (hnegative z (interior_subset hz)).le
  exact (solution_value hI hAnti hG h₁ hx).trans (solution_value hI hAnti hG h₂ hx).symm
