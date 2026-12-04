import OMAStatements.S_mo_268118
import Mathlib

namespace OMA.P_mo_268118

open Filter Complex
open scoped Topology

private theorem powerDerivative (s w : ℂ) (hw : w ∈ slitPlane) :
    HasDerivAt (fun t : ℂ => t ^ s) (s * w ^ s / w) w := by
  have hw0 := slitPlane_ne_zero hw
  simpa [cpow_sub _ _ hw0, div_eq_mul_inv, mul_assoc] using
    (hasDerivAt_id w).cpow_const (c := s) hw

private theorem weightDerivative (α b p : ℂ) (hp : p ≠ 0) (w : ℂ)
    (hw : w ∈ slitPlane) :
    HasDerivAt (fun t : ℂ => t ^ α * exp (-(b * t ^ p / p)))
      (w ^ α * exp (-(b * w ^ p / p)) * (α - b * w ^ p) / w) w := by
  have hw0 := slitPlane_ne_zero hw
  let E := exp (-(b * w ^ p / p))
  have h := (powerDerivative α w hw).mul
    (((powerDerivative p w hw).const_mul b).div_const p).neg.cexp
  change HasDerivAt (fun t : ℂ => t ^ α * exp (-(b * t ^ p / p)))
    (α * w ^ α / w * E + w ^ α * (E * -(b * (p * w ^ p / w) / p))) w at h
  have hd : α * w ^ α / w * E + w ^ α * (E * -(b * (p * w ^ p / w) / p)) =
      w ^ α * E * (α - b * w ^ p) / w := by
    field_simp [hp, hw0]
    <;> ring
  exact hd ▸ h

theorem reduction (a b c d p q x : ℂ) (f : ℂ → ℂ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hx : x ∈ slitPlane) (hf : ContDiffAt ℂ 2 f (x ^ q)) :
    let α := (1 - a) / 2
    let y : ℂ → ℂ := fun t => t ^ α * exp (-(b * t ^ p / p)) * f (t ^ q)
    let z := x ^ q
    x ^ 2 * deriv (deriv y) x + x * (a + 2 * b * x ^ p) * deriv y x +
        (c + d * x ^ (2 * q) + b * (a + p - 1) * x ^ p + b ^ 2 * x ^ (2 * p)) * y x = 0 ↔
      z ^ 2 * deriv (deriv f) z + z * deriv f z + ((d * z ^ 2 + c - α ^ 2) / q ^ 2) * f z = 0 := by
  let α : ℂ := (1 - a) / 2
  let z : ℂ → ℂ := fun w => w ^ q
  let W : ℂ → ℂ := fun w => w ^ α * exp (-(b * w ^ p / p))
  let r : ℂ → ℂ := fun w => α - b * w ^ p
  let y : ℂ → ℂ := fun w => W w * f (z w)
  let A : ℂ → ℂ := fun w => r w * f (z w) + q * (z w * deriv f (z w))
  have hx0 := slitPlane_ne_zero hx
  have hz := powerDerivative q x hx
  have hW := weightDerivative α b p hp x hx
  have hf0 := hf.differentiableAt (by simp)
  have hf1 := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hnear : ∀ᶠ w in 𝓝 x, ContDiffAt ℂ 2 f (z w) :=
    hz.continuousAt.tendsto.eventually (hf.eventually (by simp))
  have hfirst : (deriv y) =ᶠ[𝓝 x] (fun w => W w * A w / w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hx, hnear] with w hw hfw
    have hw0 := slitPlane_ne_zero hw
    have hf0w := hfw.differentiableAt (by simp)
    have h : HasDerivAt y
        (W w * r w / w * f (z w) + W w * (deriv f (z w) * (q * z w / w))) w :=
      (weightDerivative α b p hp w hw).mul
        (hf0w.hasDerivAt.comp w (powerDerivative q w hw))
    rw [h.deriv]
    dsimp only [A]
    field_simp [hw0]
    <;> ring
  let A₁ : ℂ :=
    -(b * p * x ^ p) * f (z x) + r x * (q * z x * deriv f (z x)) +
      q ^ 2 * z x * deriv f (z x) + q ^ 2 * (z x) ^ 2 * deriv (deriv f) (z x)
  have hr := (((powerDerivative p x hx).const_mul b).const_sub α)
  have hA : HasDerivAt A (A₁ / x) x := by
    have h := (hr.mul (hf0.hasDerivAt.comp x hz)).add
      ((hz.mul (hf1.hasDerivAt.comp x hz)).const_mul q)
    refine h.congr_deriv ?_
    change -(b * (p * x ^ p / x)) * f (z x) + r x * (deriv f (z x) * (q * z x / x)) +
      q * (q * z x / x * deriv f (z x) + z x * (deriv (deriv f) (z x) * (q * z x / x))) =
      A₁ / x
    dsimp only [A₁]
    field_simp [hx0]
    <;> ring
  have hsecond := ((hW.mul hA).div (hasDerivAt_id x) hx0).congr_of_eventuallyEq hfirst
  have hscaledFirst : x * deriv y x = W x * A x := by
    rw [hfirst.eq_of_nhds]
    change x * (W x * A x / x) = _
    field_simp [hx0]
    <;> ring
  have hscaledSecond : x ^ 2 * deriv (deriv y) x = W x * ((r x - 1) * A x + A₁) := by
    rw [hsecond.deriv]
    dsimp only [id]
    change x ^ 2 * (((W x * r x / x * A x + W x * (A₁ / x)) * x -
      W x * A x * 1) / x ^ 2) = _
    field_simp [hx0]
    <;> ring
  change x ^ 2 * deriv (deriv y) x + x * (a + 2 * b * x ^ p) * deriv y x +
      (c + d * x ^ (2 * q) + b * (a + p - 1) * x ^ p + b ^ 2 * x ^ (2 * p)) * y x = 0 ↔
    (z x) ^ 2 * deriv (deriv f) (z x) + z x * deriv f (z x) +
      ((d * (z x) ^ 2 + c - α ^ 2) / q ^ 2) * f (z x) = 0
  have hcalc :
      x ^ 2 * deriv (deriv y) x + x * (a + 2 * b * x ^ p) * deriv y x +
        (c + d * x ^ (2 * q) + b * (a + p - 1) * x ^ p + b ^ 2 * x ^ (2 * p)) * y x =
      W x * q ^ 2 * ((z x) ^ 2 * deriv (deriv f) (z x) + z x * deriv f (z x) +
        ((d * (z x) ^ 2 + c - α ^ 2) / q ^ 2) * f (z x)) := by
    rw [mul_right_comm x, hscaledFirst, hscaledSecond]
    have hpow (s : ℂ) : x ^ (2 * s) = (x ^ s) ^ 2 := by
      rw [two_mul, cpow_add _ _ hx0, pow_two]
    rw [hpow p, hpow q]
    dsimp only [y, r, A, A₁, α, z]
    field_simp [hq]
    <;> ring
  have hW0 : W x ≠ 0 :=
    mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hx0)) (exp_ne_zero _)
  rw [hcalc]
  simp [mul_eq_zero, hW0, hq]

end OMA.P_mo_268118

theorem OMA.solution : type_of% @OMA.S_mo_268118.main := by
  exact OMA.P_mo_268118.reduction
