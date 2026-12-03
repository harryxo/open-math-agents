import OMAStatements.S_mo_238520
import Mathlib

namespace OMA.P_mo_238520

open OMA.S_mo_238520

private lemma deriv_velocity (R k u v : ℝ) :
    deriv (fun w => L R k u w) v = 6 * v := by
  have h : HasDerivAt (fun w => L R k u w) _ v :=
    ((((hasDerivAt_id' v).pow 2).const_mul 3).add
      (hasDerivAt_const v ((R / 2) * u ^ 2))).sub
      (hasDerivAt_const v ((k / 4) * u ^ 4))
  rw [h.deriv]
  ring

private lemma deriv_field (R k u v : ℝ) :
    deriv (fun w => L R k w v) u = R * u - k * u ^ 3 := by
  have h : HasDerivAt (fun w => L R k w v) _ u :=
    ((hasDerivAt_const u (3 * v ^ 2)).add (((hasDerivAt_id' u).pow 2).const_mul (R / 2))).sub
      (((hasDerivAt_id' u).pow 4).const_mul (k / 4))
  rw [h.deriv]
  ring

end OMA.P_mo_238520

open OMA.P_mo_238520 in
theorem OMA.solution : type_of% @OMA.S_mo_238520.main := by
  intro R k φ x hφ
  simp_rw [deriv_velocity, deriv_field]
  rw [(hφ.hasDerivAt.const_mul (6 : ℝ)).deriv]
  ring
