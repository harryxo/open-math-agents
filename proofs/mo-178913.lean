import OMAStatements.S_mo_178913
import Mathlib

open MeasureTheory
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_178913.main := by
  intro n ι _ region f hconvex
  rw [← integral_indicator₀ ((convex_iInter hconvex).nullMeasurableSet volume)]
  apply integral_congr_ae
  filter_upwards [] with x
  have hprod : (∏ i, (region i).indicator (fun _ => (1 : ℝ)) x) =
      (⋂ i, region i).indicator (fun _ => 1) x := by
    have h := prod_indicator_const_apply Finset.univ region
      (1 : EuclideanSpace ℝ (Fin n) → ℝ) x
    simp at h
    simpa only [Pi.one_def] using h
  rw [hprod]
  simpa only [one_mul] using
    (Set.indicator_mul_left (⋂ i, region i) (fun _ => (1 : ℝ)) f (i := x))
