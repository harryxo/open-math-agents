import OMAStatements.S_mo_31836
import Mathlib

namespace OMA.P_mo_31836

private theorem toCircle_radians (x : ℝ) :
    AddCircle.toCircle (x : AddCircle (2 * Real.pi)) = Circle.exp x := by
  rw [AddCircle.toCircle_apply_mk, div_self (by positivity : (2 : ℝ) * Real.pi ≠ 0), one_mul]

private theorem chord_le_arc (x : AddCircle (2 * Real.pi)) :
    ‖(AddCircle.toCircle x : ℂ) - 1‖ ≤ ‖x‖ := by
  let w := AddCircle.toCircle x
  let θ := Complex.arg (w : ℂ)
  have hrepr : (θ : AddCircle (2 * Real.pi)) = x := by
    apply AddCircle.injective_toCircle (by positivity)
    change AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) = w
    rw [toCircle_radians]
    exact Circle.exp_arg w
  have hθ : |θ| ≤ |(2 : ℝ) * Real.pi| / 2 := by
    rw [abs_of_pos (by positivity : 0 < (2 : ℝ) * Real.pi),
      show (2 : ℝ) * Real.pi / 2 = Real.pi by ring]
    exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg (w : ℂ)).le, Complex.arg_le_pi (w : ℂ)⟩
  have harc : ‖(θ : AddCircle (2 * Real.pi))‖ = ‖θ‖ := by
    rw [Real.norm_eq_abs]
    exact (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).mpr hθ
  have heq : ((Circle.exp θ : Circle) : ℂ) = (w : ℂ) :=
    congrArg (fun z : Circle => (z : ℂ)) (Circle.exp_arg w)
  calc
    ‖(AddCircle.toCircle x : ℂ) - 1‖ = ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by
      change ‖(w : ℂ) - 1‖ = _
      rw [← heq, Circle.coe_exp, mul_comm (θ : ℂ) Complex.I]
    _ ≤ ‖θ‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = ‖x‖ := harc.symm.trans (congrArg norm hrepr)

private theorem reciprocal_from_lcm (χ : AddChar ℚ Circle) (r : ℕ) (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Nat.lcmUpto r ∧
      ‖(χ (n : ℚ)⁻¹ : ℂ) - 1‖ ≤ 2 * Real.pi / ((r : ℝ) + 1) := by
  let M := Nat.lcmUpto r
  let x : AddCircle (2 * Real.pi) := (Complex.arg (χ (M : ℚ)⁻¹ : ℂ) : ℝ)
  let _ : Fact (0 < (2 : ℝ) * Real.pi) := ⟨by positivity⟩
  obtain ⟨j, hj, hclose⟩ := AddCircle.exists_norm_nsmul_le x hr
  have hj' := Set.mem_Icc.mp hj
  have hj0 : 0 < j := hj'.1
  have hjdvd : j ∣ M := by
    exact Finset.dvd_lcm (s := Finset.Icc 1 r) (f := id) (Finset.mem_Icc.mpr hj')
  obtain ⟨n, hn⟩ := hjdvd
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => Nat.lcmUpto_ne_zero r (by simpa [h] using hn)
  have hnM : n ≤ M := calc
    n = 1 * n := (one_mul n).symm
    _ ≤ j * n := Nat.mul_le_mul_right n hj'.1
    _ = M := hn.symm
  have hrat : j • (M : ℚ)⁻¹ = (n : ℚ)⁻¹ := by
    have hjq : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj0.ne'
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    rw [nsmul_eq_mul, hn, Nat.cast_mul]
    field_simp
  have hc : AddCircle.toCircle (j • x) = χ (n : ℚ)⁻¹ := by
    rw [AddCircle.toCircle_nsmul]
    have hx : AddCircle.toCircle x = χ (M : ℚ)⁻¹ := by
      dsimp only [x]
      rw [toCircle_radians, Circle.exp_arg]
    rw [hx, ← χ.map_nsmul_eq_pow, hrat]
  refine ⟨n, hn0, hnM, ?_⟩
  rw [← hc]
  exact (chord_le_arc (j • x)).trans (by simpa only [Nat.cast_add, Nat.cast_one] using hclose)

end OMA.P_mo_31836

open OMA.P_mo_31836

theorem OMA.solution : type_of% @OMA.S_mo_31836.main := by
  intro χ ε hε
  let a := 2 * Real.pi / ε
  let r := ⌊a⌋₊ + 1
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hr0 : 0 < r := Nat.succ_pos _
  have hr_lower : a < (r : ℝ) := by simpa [r] using Nat.lt_floor_add_one a
  have hr_upper : (r : ℝ) ≤ a + 1 := by
    simp only [r, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le ha0]
  obtain ⟨n, hn, hnm, hclose⟩ := reciprocal_from_lcm χ r hr0
  refine ⟨n, hn, ?_, hclose.trans_lt ?_⟩
  · have hM0 : (0 : ℝ) < Nat.lcmUpto r := by exact_mod_cast Nat.lcmUpto_pos r
    have hlog : Real.log (Nat.lcmUpto r) ≤ (Real.log 4 + 4) * (r : ℝ) := by
      rw [← Chebyshev.psi_eq_log_lcmUpto]
      exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg r)
    calc
      (n : ℝ) ≤ (Nat.lcmUpto r : ℝ) := by exact_mod_cast hnm
      _ = Real.exp (Real.log (Nat.lcmUpto r)) := (Real.exp_log hM0).symm
      _ ≤ Real.exp ((Real.log 4 + 4) * (r : ℝ)) := Real.exp_le_exp.mpr hlog
      _ ≤ Real.exp ((Real.log 4 + 4) * (a + 1)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hr_upper (by positivity)
  · have hm : 2 * Real.pi < (r : ℝ) * ε := (div_lt_iff₀ hε).mp hr_lower
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) + 1)).mpr
    nlinarith only [hm, hε]
