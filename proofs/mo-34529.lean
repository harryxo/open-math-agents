import OMAStatements.S_mo_34529
import Mathlib

namespace OMA.P_mo_34529

open Real

private theorem pow_mul_linear_le_one {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    (1 + d) ^ n * (1 - (n : ℝ) * d) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans ih
    calc
      (1 + d) * (1 - ((n : ℝ) + 1) * d) =
          1 - (n : ℝ) * d - ((n : ℝ) + 1) * d ^ 2 := by ring
      _ ≤ 1 - (n : ℝ) * d := sub_le_self _ (by positivity)

private theorem cosine_gap {w : ℝ} (hw : 1 ≤ w) :
    2 / w ^ 2 ≤ 1 - cos (π / w) := by
  have wp : 0 < w := by linarith
  have hx : 0 ≤ π / (2 * w) := by positivity
  have hy : π / (2 * w) ≤ π / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * w)).2
    nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hw)]
  have hs : 1 / w ≤ sin (π / (2 * w)) := by
    convert mul_le_sin hx hy using 1
    field_simp [pi_ne_zero, wp.ne']
    <;> ring
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / w) hs 2
  rw [div_pow, one_pow] at hsq
  calc
    2 / w ^ 2 = 2 * (1 / w ^ 2) := by ring
    _ ≤ 2 * sin (π / (2 * w)) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = 1 - cos (π / w) := by
      rw [show π / w = 2 * (π / (2 * w)) by ring, cos_two_mul_eq_one_sub]
      ring

private theorem sine_product_nonneg {w θ : ℝ} (hw : 1 ≤ w) (hθ : |θ| ≤ π / w) :
    0 ≤ sin (w * θ) * sin θ := by
  have wp : 0 < w := by linarith
  have ha : w * |θ| ≤ π := by
    simpa only [mul_comm w] using (le_div_iff₀ wp).mp hθ
  have hb : |θ| ≤ π := by
    calc
      |θ| = 1 * |θ| := (one_mul _).symm
      _ ≤ w * |θ| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
      _ ≤ π := ha
  by_cases h : 0 ≤ θ
  · rw [abs_of_nonneg h] at ha hb
    exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) ha)
      (sin_nonneg_of_nonneg_of_le_pi h hb)
  · have hn := le_of_not_ge h
    simp only [abs_of_nonpos hn, mul_neg] at ha hb
    have hsin := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hn) hb
    have hwθ : w * θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos wp.le hn
    have hsinw := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hwθ) ha
    rw [sin_neg] at hsin hsinw
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

private noncomputable def onCircle (a b w θ : ℝ) : ℂ :=
  (a : ℂ) * Complex.exp ((w * θ : ℝ) * Complex.I) +
    (b : ℂ) * Complex.exp (θ * Complex.I) - 1

private theorem onCircle_re (a b w θ : ℝ) :
    (onCircle a b w θ).re = a * cos (w * θ) + b * cos θ - 1 := by
  simp only [onCircle, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re, Complex.exp_ofReal_mul_I_re]

private theorem onCircle_im (a b w θ : ℝ) :
    (onCircle a b w θ).im = a * sin (w * θ) + b * sin θ := by
  simp only [onCircle, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.one_im, sub_zero, Complex.exp_ofReal_mul_I_im]

private theorem onCircle_lower_bound {a b w θ : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hw : 1 ≤ w) (hc₀ : 0 ≤ a + b - 1) (hc₁ : a + b - 1 ≤ b / w ^ 2)
    (hθ : |θ| ≤ π) :
    a + b - 1 ≤ ‖onCircle a b w θ‖ := by
  have hu : 0 ≤ 1 - cos (w * θ) := sub_nonneg.mpr (cos_le_one _)
  have hv : 0 ≤ 1 - cos θ := sub_nonneg.mpr (cos_le_one _)
  by_cases hnear : |θ| ≤ π / w
  · have hsin := sine_product_nonneg hw hnear
    apply (sq_le_sq₀ hc₀ (norm_nonneg _)).mp
    have hd : ‖onCircle a b w θ‖ ^ 2 - (a + b - 1) ^ 2 =
        2 * (a * (1 - b) * (1 - cos (w * θ)) +
          b * (1 - a) * (1 - cos θ) +
          a * b * ((1 - cos (w * θ)) * (1 - cos θ) + sin (w * θ) * sin θ)) := by
      rw [Complex.sq_norm, Complex.normSq_apply, onCircle_re, onCircle_im]
      have hunit₁ : (cos (w * θ)) ^ 2 + (sin (w * θ)) ^ 2 = 1 := cos_sq_add_sin_sq _
      have hunit₂ : (cos θ) ^ 2 + (sin θ) ^ 2 = 1 := cos_sq_add_sin_sq _
      linear_combination a ^ 2 * hunit₁ + b ^ 2 * hunit₂
    have h₁ := mul_nonneg (mul_nonneg ha₀ (sub_nonneg.mpr hb₁)) hu
    have h₂ := mul_nonneg (mul_nonneg hb₀ (sub_nonneg.mpr ha₁)) hv
    have h₃ := mul_nonneg (mul_nonneg ha₀ hb₀) (add_nonneg (mul_nonneg hu hv) hsin)
    linarith
  · have hcos := cos_le_cos_of_nonneg_of_le_pi
      (by positivity : 0 ≤ π / w) hθ (le_of_not_ge hnear)
    rw [cos_abs] at hcos
    have hgap : 2 / w ^ 2 ≤ 1 - cos θ := by linarith [cosine_gap hw]
    have hb := mul_le_mul_of_nonneg_left hgap hb₀
    rw [show b * (2 / w ^ 2) = 2 * (b / w ^ 2) by ring] at hb
    calc
      a + b - 1 ≤ -(onCircle a b w θ).re := by
        rw [onCircle_re]
        nlinarith [mul_nonneg ha₀ hu]
      _ ≤ |(onCircle a b w θ).re| := neg_le_abs _
      _ ≤ ‖onCircle a b w θ‖ := Complex.abs_re_le_norm _

private theorem phase_exp (w : ℕ) (θ : ℝ) :
    (Complex.exp (θ * Complex.I)) ^ w =
      Complex.exp (((w : ℝ) * θ : ℝ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [mul_assoc]

private theorem f_onCircle (t w : ℕ) (r θ : ℝ) :
    OMA.S_mo_34529.f t w ((r : ℂ) * Complex.exp (θ * Complex.I)) =
      onCircle ((1 - 1 / (t : ℝ)) * r ^ w) (r / (t : ℝ)) (w : ℝ) θ := by
  unfold OMA.S_mo_34529.f onCircle
  rw [mul_pow, phase_exp]
  push_cast
  ring

private theorem radial_bound (t w : ℕ) (ht : 2 ≤ t) (hw : 2 ≤ w) (φ : ℝ) :
    ‖OMA.S_mo_34529.f t w ((1 + 1 / ((t : ℝ) * (w : ℝ) ^ 3) : ℝ) : ℂ)‖ ≤
      ‖OMA.S_mo_34529.f t w (((1 + 1 / ((t : ℝ) * (w : ℝ) ^ 3) : ℝ) : ℂ) *
        Complex.exp (φ * Complex.I))‖ := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have ht₀ : 0 < (t : ℝ) := by linarith
  have hw₀ : 0 < (w : ℝ) := by linarith
  let q : ℝ := 1 / (t : ℝ)
  let d : ℝ := 1 / ((t : ℝ) * (w : ℝ) ^ 3)
  let r := 1 + d
  let u := (w : ℝ) * d
  let a := (1 - q) * r ^ w
  let b := r / (t : ℝ)
  have hq₀ : 0 ≤ q := by positivity
  have hq₁ : q ≤ 1 / 2 := by
    exact one_div_le_one_div_of_le (by norm_num) ht'
  have hd : 0 ≤ d := by positivity
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hru : r ^ w * (1 - u) ≤ 1 := pow_mul_linear_le_one hd w
  have hu₀ : 0 ≤ u := by positivity
  have hu_eq : u = q / (w : ℝ) ^ 2 := by
    dsimp [u, d, q]
    field_simp [ht₀.ne', hw₀.ne']
  have hu : u ≤ q / 2 := by
    have hw₂ : (2 : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith
    rw [hu_eq]
    exact div_le_div_of_nonneg_left hq₀ (by norm_num) hw₂
  have hd' : d ≤ u / 2 := by
    dsimp [u]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw') hd]
  have hb_eq : b = q * r := by dsimp [b, q]; ring
  have ha₀ : 0 ≤ a :=
    mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  have ha' : a ≤ 1 - q / 2 := by
    have hfactor : 1 - q ≤ (1 - u) * (1 - q / 2) := by
      nlinarith [mul_nonneg hu₀ hq₀]
    calc
      a ≤ r ^ w * ((1 - u) * (1 - q / 2)) := by
        rw [show a = r ^ w * (1 - q) by dsimp [a]; ring]
        exact mul_le_mul_of_nonneg_left hfactor (pow_nonneg (by linarith) _)
      _ = r ^ w * (1 - u) * (1 - q / 2) := by ring
      _ ≤ 1 - q / 2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hru (by linarith : 0 ≤ 1 - q / 2)
  have hb₀ : 0 ≤ b := by positivity
  have hb₁ : b ≤ 1 := by
    have hr' : r ≤ (t : ℝ) := by dsimp [r]; linarith
    exact (div_le_iff₀ ht₀).2 (by simpa using hr')
  have hC : a + b - 1 = (1 - q) * (r ^ w - 1) + q * d := by
    rw [hb_eq]
    dsimp only [a]
    rw [show r = 1 + d from rfl]
    ring
  have hc₀ : 0 ≤ a + b - 1 := by
    rw [hC]
    exact add_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr (one_le_pow₀ hr)))
      (mul_nonneg hq₀ hd)
  have hsmall : a + b - 1 ≤ u := by
    have hpow : r ^ w - 1 ≤ u * r ^ w := by nlinarith
    calc
      a + b - 1 ≤ u * a + q * d := by
        rw [hC]
        dsimp only [a]
        nlinarith [mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ 1 - q)]
      _ ≤ u * (1 - q / 2) + q * (u / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left ha' hu₀) (mul_le_mul_of_nonneg_left hd' hq₀)
      _ = u := by ring
  have hc₁ : a + b - 1 ≤ b / (w : ℝ) ^ 2 := by
    have hbu : u ≤ b / (w : ℝ) ^ 2 := by
      rw [hu_eq, hb_eq]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hq₀ (sub_nonneg.mpr hr)])
        (by positivity)
    exact hsmall.trans hbu
  let z := Complex.exp (φ * Complex.I)
  let θ := z.arg
  have hz : Complex.exp (θ * Complex.I) = z := by
    have hn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simpa only [hn, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z
  change ‖OMA.S_mo_34529.f t w (r : ℂ)‖ ≤ ‖OMA.S_mo_34529.f t w ((r : ℂ) * z)‖
  rw [← hz, f_onCircle]
  have hf : OMA.S_mo_34529.f t w (r : ℂ) = ((a + b - 1 : ℝ) : ℂ) := by
    unfold OMA.S_mo_34529.f
    dsimp only [a, b, q]
    push_cast
    rfl
  rw [hf, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc₀]
  exact onCircle_lower_bound ha₀ (by linarith) hb₀ hb₁ (by linarith) hc₀ hc₁
    (Complex.abs_arg_le_pi z)

end OMA.P_mo_34529

theorem OMA.solution : type_of% @OMA.S_mo_34529.main := by
  exact OMA.P_mo_34529.radial_bound
