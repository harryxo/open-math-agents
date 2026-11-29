import OMAStatements.S_mo_140407
import Mathlib

namespace OMA.P_mo_140407

open MeasureTheory OMA.S_mo_140407

private theorem gaussian_envelope {lam : ℝ} (hlam : 0 < lam) (c h x : ℝ) :
    Real.exp (c * (|x| + |h|) - lam / 2 * x ^ 2) ≤
      Real.exp (c * |h| + c ^ 2 / lam) * Real.exp (-(lam / 4) * x ^ 2) := by
  have hx : c * |x| - lam / 4 * x ^ 2 ≤ c ^ 2 / lam := by
    rw [← sq_abs x]
    apply (le_div_iff₀ hlam).2
    nlinarith [sq_nonneg (lam / 2 * |x| - c)]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hx]

theorem estimate (lam η : ℝ) (hlam : 0 < lam) (hη : 0 < η)
    (h : ℝ) (L : NNReal) (u : ℝ → ℝ) (hu : u h = 0) (hLip : LipschitzWith L u) :
    Integrable (density lam η u) ∧ Integrable (fun x => u x * density lam η u x) ∧
      0 < (∫ x, density lam η u x) ∧
      (∫ x, u x * density lam η u x) / (∫ x, density lam η u x) ≤ bound lam η h L := by
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hcont : Continuous u := hLip.continuous
  have hgrowth (x : ℝ) : |u x| ≤ (L : ℝ) * (|x| + |h|) := calc
    |u x| = dist (u x) (u h) := by rw [Real.dist_eq, hu, sub_zero]
    _ ≤ (L : ℝ) * dist x h := hLip.dist_le_mul x h
    _ ≤ (L : ℝ) * (|x| + |h|) := by
      apply mul_le_mul_of_nonneg_left _ hL
      rw [Real.dist_eq, sub_eq_add_neg]
      simpa using abs_add_le x (-h)
  have hpos (x : ℝ) : 0 < density lam η u x := by unfold density; positivity
  have htilt (x : ℝ) : -η * u x ≤ η * |u x| := by
    simpa only [mul_neg, neg_mul] using mul_le_mul_of_nonneg_left (neg_le_abs (u x)) hη.le
  let c := (η + 1) * (L : ℝ)
  let C := Real.exp (c * |h| + c ^ 2 / lam)
  have hmajor : Integrable (fun x : ℝ => C * Real.exp (-(lam / 4) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < lam / 4)).const_mul C
  have henv (x : ℝ) :
      Real.exp ((η + 1) * |u x| - lam / 2 * x ^ 2) ≤
        C * Real.exp (-(lam / 4) * x ^ 2) := by
    calc
      _ ≤ Real.exp (c * (|x| + |h|) - lam / 2 * x ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hx := mul_le_mul_of_nonneg_left (hgrowth x) (by positivity : 0 ≤ η + 1)
        dsimp [c]
        nlinarith only [hx]
      _ ≤ _ := gaussian_envelope hlam c h x
  have hcD : Continuous (density lam η u) := by unfold density; fun_prop
  have hd : Integrable (density lam η u) := by
    refine hmajor.mono' hcD.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hpos x), density, ← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans (henv x)
    nlinarith only [htilt x, abs_nonneg (u x)]
  have hn : Integrable (fun x => u x * density lam η u x) := by
    refine hmajor.mono' (hcont.mul hcD).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos x), density, ← Real.exp_add]
    calc
      _ ≤ Real.exp |u x| * Real.exp (-η * u x + -(lam / 2) * x ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp |u x|]
      _ ≤ _ := by
        rw [← Real.exp_add]
        refine (Real.exp_le_exp.mpr ?_).trans (henv x)
        nlinarith only [htilt x]
  let d := lam / 2 + η * (L : ℝ)
  let K := Real.exp (-η * L * (1 + |h|))
  have hdpos : 0 < d := by
    dsimp [d]
    positivity
  have hfloor (x : ℝ) : K * Real.exp (-d * x ^ 2) ≤ density lam η u x := by
    dsimp [K, d, density]
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hx : |x| ≤ x ^ 2 + 1 := by
      rw [← sq_abs x]
      nlinarith [sq_nonneg (|x| - 1 / 2)]
    have hxh : |x| + |h| ≤ x ^ 2 + 1 + |h| := by linarith only [hx]
    have hu' : u x ≤ (L : ℝ) * (x ^ 2 + 1 + |h|) :=
      (le_abs_self _).trans ((hgrowth x).trans
        (mul_le_mul_of_nonneg_left hxh hL))
    have hh := mul_le_mul_of_nonneg_left hu' hη.le
    nlinarith only [hh]
  have hden := integral_mono ((integrable_exp_neg_mul_sq hdpos).const_mul K) hd hfloor
  rw [integral_const_mul, integral_gaussian] at hden
  have hfloorPos : 0 < K * Real.sqrt (Real.pi / d) := by
    dsimp [K]
    positivity
  have hdenPos : 0 < ∫ x, density lam η u x := hfloorPos.trans_le hden
  have hceil (x : ℝ) :
      u x * density lam η u x ≤ (1 / η) * Real.exp (-(lam / 2) * x ^ 2) := by
    have hx : η * u x ≤ Real.exp (η * u x) := by linarith [Real.add_one_le_exp (η * u x)]
    have he := mul_le_mul_of_nonneg_right hx (Real.exp_pos (-η * u x)).le
    rw [← Real.exp_add, show η * u x + -η * u x = 0 by ring, Real.exp_zero] at he
    have hu' : u x * Real.exp (-η * u x) ≤ 1 / η := by
      apply (le_div_iff₀ hη).2
      simpa only [mul_comm, mul_left_comm, mul_assoc] using he
    unfold density
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu' (Real.exp_pos _).le
  have hnum := integral_mono hn
    ((integrable_exp_neg_mul_sq (by positivity : 0 < lam / 2)).const_mul (1 / η)) hceil
  rw [integral_const_mul, integral_gaussian] at hnum
  refine ⟨hd, hn, hdenPos, ?_⟩
  calc
    _ ≤ ((1 / η) * Real.sqrt (Real.pi / (lam / 2))) / (∫ x, density lam η u x) :=
      div_le_div_of_nonneg_right hnum hdenPos.le
    _ ≤ ((1 / η) * Real.sqrt (Real.pi / (lam / 2))) / (K * Real.sqrt (Real.pi / d)) :=
      div_le_div_of_nonneg_left (by positivity) hfloorPos hden
    _ = bound lam η h L := by
      unfold bound
      dsimp [K, d]
      rw [one_div_mul_eq_div, div_div]

end OMA.P_mo_140407

theorem OMA.solution : type_of% @OMA.S_mo_140407.main := by
  exact OMA.P_mo_140407.estimate
