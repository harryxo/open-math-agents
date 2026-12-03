import OMAStatements.S_mo_267356
import Mathlib

namespace OMA.P_mo_267356

open Complex OMA.S_mo_267356

private noncomputable def mob (a b c d : ℝ) (z : ℂ) : ℂ :=
  ((a : ℂ) * z + b) / ((c : ℂ) * z + d)

private theorem denom_ne_zero {a b c d : ℝ} (h : 0 < a * d - b * c) {z : ℂ}
    (hz : 0 < z.im) : (c : ℂ) * z + d ≠ 0 := by
  intro he
  have him := congrArg Complex.im he
  simp [Complex.mul_im] at him
  have hc : c = 0 := him.resolve_right (ne_of_gt hz)
  have hd : d = 0 := by simpa [hc] using he
  simp [hc, hd] at h

private theorem mob_pos {a b c d : ℝ} {z : ℂ} (h : 0 < a * d - b * c)
    (hz : 0 < z.im) : 0 < (mob a b c d z).im := by
  unfold mob
  rw [Complex.div_im, ← sub_div]
  apply div_pos _ (Complex.normSq_pos.mpr (denom_ne_zero h hz))
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  convert mul_pos h hz using 1
  ring

private theorem mob_comp {a b c d e f g h : ℝ} {z : ℂ}
    (hdet : 0 < e * h - f * g) (hz : 0 < z.im) :
    mob a b c d (mob e f g h z) =
      mob (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) z := by
  have hinner := denom_ne_zero hdet hz
  have hlinear (r s : ℝ) :
      (r : ℂ) * (((e : ℂ) * z + f) / ((g : ℂ) * z + h)) + s =
        ((↑(r * e + s * g) : ℂ) * z + ↑(r * f + s * h)) / ((g : ℂ) * z + h) := by
    apply (eq_div_iff hinner).mpr
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hinner]
    push_cast
    ring
  unfold mob
  rw [hlinear a b, hlinear c d, div_div_div_cancel_right₀ hinner]

private noncomputable abbrev translate := mob 1 1 0 1
private noncomputable abbrev shear := mob 1 0 4 1
private noncomputable abbrev L := mob 1 (-1) 4 (-3)
private noncomputable abbrev A₀ := mob 3 0 0 1
private noncomputable abbrev A₁ := mob 1 0 0 3
private noncomputable abbrev A₂ := mob 1 1 0 3
private noncomputable abbrev A₃ := mob 1 2 0 3

private theorem L_eq (z : ℂ) : L z = shear (z - 1) := by
  simp only [L, shear, mob]
  push_cast
  congr 1 <;> ring

private theorem translate_A₁ (z : ℂ) : A₁ (translate z) = A₂ z := by
  norm_num [mob]

private theorem translate_A₂ (z : ℂ) : A₂ (translate z) = A₃ z := by
  norm_num [mob]
  ring

private theorem translate_A₃ (z : ℂ) : A₃ (translate z) = translate (A₁ z) := by
  norm_num [mob]
  ring

private theorem translate_A₀ (z : ℂ) :
    A₀ (translate z) = translate (translate (translate (A₀ z))) := by
  norm_num [mob]
  ring

private theorem shear_A₀ {z : ℂ} (hz : 0 < z.im) : L (A₀ (shear z)) = A₂ z := by
  simp (disch := first | exact hz | norm_num) only [L, A₀, A₂, shear, mob_comp]
  norm_num [mob]
  ring

private theorem shear_A₁ {z : ℂ} (hz : 0 < z.im) :
    A₁ (shear z) = shear (shear (shear (A₁ z))) := by
  simp (disch := first | exact hz | norm_num) only [A₁, shear, mob_comp]
  norm_num

private theorem shear_A₂ {z : ℂ} (hz : 0 < z.im) : A₂ (shear z) = L (L (L (A₃ z))) := by
  simp (disch := first | exact hz | norm_num) only [A₂, A₃, L, shear, mob_comp]
  norm_num

private theorem shear_A₃ {z : ℂ} (hz : 0 < z.im) :
    L (A₃ (shear z)) = translate (A₀ z) := by
  simp (disch := first | exact hz | norm_num) only [L, A₃, shear, translate, A₀, mob_comp]
  norm_num [mob]
  ring

private theorem root_pow (n : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / 8)) ^ n =
      Complex.exp (2 * (n : ℂ) * Real.pi * Complex.I / 8) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private theorem root_eighth :
    (Complex.exp (2 * Real.pi * Complex.I / 8)) ^ 8 = 1 := by
  rw [root_pow, ← Complex.exp_two_pi_mul_I]
  congr 1
  push_cast
  ring

theorem solution : type_of% @OMA.S_mo_267356.main := by
  intro f hfT hfR z hz
  let q : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)
  have hq₈ : q ^ 8 = 1 := root_eighth
  have hg (w : ℂ) :
      heckeG f w = f (A₀ w) + f (A₁ w) + q ^ 5 * f (A₂ w) + q ^ 2 * f (A₃ w) := by
    dsimp only [q]
    rw [root_pow, root_pow]
    norm_num [heckeG, mob]
  have htarget : Complex.exp (6 * Real.pi * Complex.I / 8) = q ^ 3 := by
    dsimp only [q]
    rw [root_pow]
    norm_num
  have hT {w : ℂ} (hw : 0 < w.im) : f (translate w) = q * f w := by
    simpa [mob] using hfT w hw
  have hR {w : ℂ} (hw : 0 < w.im) : f (shear w) = q * f w := by
    simpa [mob] using hfR w hw
  have hL {w : ℂ} (hw : 0 < w.im) : f (L w) = f w := by
    have hw' : 0 < (w - 1).im := by simpa [Complex.sub_im] using hw
    have he : translate (w - 1) = w := by simp [mob]
    rw [L_eq, hR hw', ← hT hw', he]
  have h₀ : 0 < (A₀ z).im := mob_pos (by norm_num) hz
  have h₁ : 0 < (A₁ z).im := mob_pos (by norm_num) hz
  have h₃ : 0 < (A₃ z).im := mob_pos (by norm_num) hz
  have hshear : 0 < (shear z).im := mob_pos (by norm_num) hz
  have hTripleT : f (translate (translate (translate (A₀ z)))) = q ^ 3 * f (A₀ z) := by
    have hp : 0 < (translate (A₀ z)).im := mob_pos (by norm_num) h₀
    have hp' : 0 < (translate (translate (A₀ z))).im := mob_pos (by norm_num) hp
    rw [hT hp', hT hp, hT h₀]
    ring
  have hTripleR : f (shear (shear (shear (A₁ z)))) = q ^ 3 * f (A₁ z) := by
    have hp : 0 < (shear (A₁ z)).im := mob_pos (by norm_num) h₁
    have hp' : 0 < (shear (shear (A₁ z))).im := mob_pos (by norm_num) hp
    rw [hR hp', hR hp, hR h₁]
    ring
  have hTripleL : f (L (L (L (A₃ z)))) = f (A₃ z) := by
    have hp : 0 < (L (A₃ z)).im := mob_pos (by norm_num) h₃
    have hp' : 0 < (L (L (A₃ z))).im := mob_pos (by norm_num) hp
    rw [hL hp', hL hp, hL h₃]
  have hR₀ : f (A₀ (shear z)) = f (A₂ z) := by
    rw [← shear_A₀ hz, hL (mob_pos (by norm_num) hshear)]
  have hR₃ : f (A₃ (shear z)) = q * f (A₀ z) := by
    rw [← hT h₀, ← shear_A₃ hz, hL (mob_pos (by norm_num) hshear)]
  have htrans : translate z = z + 1 := by simp [mob]
  have hshear_eq : shear z = z / (4 * z + 1) := by simp [mob]
  rw [← htrans, ← hshear_eq, htarget, hg z, hg (translate z), hg (shear z)]
  constructor
  · rw [translate_A₀, hTripleT, translate_A₁, translate_A₂, translate_A₃, hT h₁]
    linear_combination -f (A₂ z) * hq₈
  · rw [hR₀, shear_A₁ hz, hTripleR, shear_A₂ hz, hTripleL, hR₃]
    linear_combination -f (A₂ z) * hq₈

end OMA.P_mo_267356

theorem OMA.solution : type_of% @OMA.S_mo_267356.main := by
  exact OMA.P_mo_267356.solution
