import OMAStatements.S_mo_372126
import Mathlib

-- Problem: A problem on polynomial operators (MathOverflow 372126)
-- Upstream: statements/mo-372126.lean (declaration OMA.S_mo_372126.main)
-- Counterexample: P = z^2 - 2 z + 2 (degree 2), gamma = 1, z = 0, alpha = 5/6.
-- P omits 1 on the open unit disk since P - 1 = (z - 1)^2, the factor is 5/3, and
-- (5/3) * P 0 + (5/6) * P' 0 = 10/3 - 5/3 = 5/3 = (5/3) * 1.

namespace OMA.P_mo_372126

open Polynomial OMA.S_mo_372126

noncomputable def P : Polynomial ℂ := X ^ 2 - C 2 * X + C 2

lemma P_eval (z : ℂ) : P.eval z = z ^ 2 - 2 * z + 2 := by
  simp [P]

lemma P_deriv_eval (z : ℂ) : P.derivative.eval z = 2 * z - 2 := by
  simp [P]
  left
  norm_num

lemma P_coeff0 : P.coeff 0 = 2 := by
  simp [P]

lemma P_coeff2 : P.coeff 2 = 1 := by
  simp [P]

lemma P_natDegree : P.natDegree = 2 := by
  unfold P
  compute_degree!

lemma factor_eq : OMA.S_mo_372126.factor 2 P = 5 / 3 := by
  unfold OMA.S_mo_372126.factor
  rw [P_coeff0, P_coeff2]
  norm_num

lemma P_omits (z : ℂ) (hz : ‖z‖ < 1) : P.eval z ≠ 1 := by
  intro h
  rw [P_eval] at h
  have h2 : (z - 1) ^ 2 = 0 := by linear_combination h
  have h3 : z = 1 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    linear_combination this
  rw [h3] at hz
  simp at hz

end OMA.P_mo_372126

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372126.main) := by
  intro h
  have key := h 2 OMA.P_mo_372126.P 1 (by norm_num) OMA.P_mo_372126.P_natDegree
    OMA.P_mo_372126.P_omits 0 (5 / 6) (by simp) (by
      rw [norm_div]
      simp
      norm_num)
  apply key
  rw [OMA.P_mo_372126.factor_eq, OMA.P_mo_372126.P_eval, OMA.P_mo_372126.P_deriv_eval]
  push_cast
  ring
