import OMAStatements.S_mo_99150
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_99150.main := by
  intro f g hf hg
  have generatorEquiv (p : Polynomial ℚ) (hp : p ≠ C (p.coeff 0)) :
      Polynomial ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ {p} := by
    have hdegree : p.natDegree ≠ 0 := fun h => hp (eq_C_of_natDegree_eq_zero h)
    have hpzero : p ≠ 0 := fun h => hdegree (by simp [h])
    exact algEquivOfTranscendental ℚ p
      (p.transcendental hdegree (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hpzero)))
  exact ⟨(generatorEquiv f hf).symm.trans (generatorEquiv g hg)⟩
