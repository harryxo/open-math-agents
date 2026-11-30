import OMAStatements.S_mo_444650
import Mathlib

open OMA.S_mo_444650
open scoped PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_444650.main := by
  intro v _ a b
  let position (i : Fin 4) := PowerSeries.constantCoeff (v i)
  let direction (i : Fin 4) :=
    a * PowerSeries.constantCoeff (PowerSeries.derivative ℂ (v i)) +
      b * PowerSeries.constantCoeff (PowerSeries.derivative ℂ (PowerSeries.derivative ℂ (v i)))
  have tangent_coordinates (i j : Fin 4) :
      tangentLift v a b i j = position i * direction j - position j * direction i := by
    simp only [tangentLift, gaussLift, map_sub, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
      position, direction]
    ring
  simp only [kleinForm, tangent_coordinates]
  ring
