import OMAStatements.S_mo_368471
import Mathlib

open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_368471.main := by
  intro p hp
  dsimp only
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  intro A B _
  let E := lp (fun _ : ℕ => ℂ) (ENNReal.ofReal p)
  haveI : Nontrivial E := by
    refine ⟨⟨lp.single (ENNReal.ofReal p) 0 1, 0, ?_⟩⟩
    intro h
    simpa using congrArg (fun x : E => x 0) h
  change spectralRadius ℂ ((B : E →L[ℂ] E) * A) ≤ _
  exact (spectrum.spectralRadius_le_nnnorm (B * A)).trans
    (ENNReal.coe_le_coe.mpr (nnnorm_mul_le B A))
