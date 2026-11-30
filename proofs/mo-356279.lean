import OMAStatements.S_mo_356279
import Mathlib

namespace OMA.P_mo_356279

open OMA.S_mo_356279

private noncomputable def secondSide (u : ℝ) : ℝ :=
  3 * u / (12 * u - 4)

private noncomputable def fraction (u : ℝ) : ℝ :=
  u * secondSide u

private theorem denominator_pos {u : ℝ} (hu : 2 / 3 ≤ u) :
    0 < 12 * u - 4 := by
  linarith

private theorem fraction_lt {u w : ℝ} (hu : 2 / 3 ≤ u) (huw : u < w) :
    fraction u < fraction w := by
  have hw : 2 / 3 ≤ w := hu.trans huw.le
  have hprod := mul_pos (show 0 < 3 * u - 1 by linarith)
    (show 0 < w - 2 / 3 by linarith)
  have hfactor : 0 < 3 * u * w - (u + w) := by
    nlinarith only [hprod, hu]
  have hdiff := mul_pos (sub_pos.mpr huw) hfactor
  unfold fraction secondSide
  rw [← mul_div_assoc, ← mul_div_assoc,
    div_lt_div_iff₀ (denominator_pos hu) (denominator_pos hw)]
  nlinarith only [hdiff]

private theorem corner_area {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    area (0, 0) (x, 0) (0, y) = x * y / 2 := by
  simp [area, abs_of_nonneg (mul_nonneg hx hy)]

private theorem horizontal_length {x : ℝ} (hx : 0 ≤ x) :
    sideLength (0, 0) (x, 0) = x := by
  simp [sideLength, Real.sqrt_sq_eq_abs, abs_of_nonneg hx]

private theorem vertical_length {y : ℝ} (hy : 0 ≤ y) :
    sideLength (0, 0) (0, y) = y := by
  simp [sideLength, Real.sqrt_sq_eq_abs, abs_of_nonneg hy]

private theorem full_area : area (0, 0) (3, 0) (0, 4) = 6 := by
  rw [corner_area (by norm_num) (by norm_num)]
  norm_num

private theorem full_length :
    sideLength (0, 0) (3, 0) + sideLength (3, 0) (0, 4) +
      sideLength (0, 4) (0, 0) = 12 := by
  have sqrt25 : Real.sqrt (25 : ℝ) = 5 := by
    convert Real.sqrt_sq (show 0 ≤ (5 : ℝ) by norm_num) using 1
    norm_num
  have sqrt16 : Real.sqrt (16 : ℝ) = 4 := by
    convert Real.sqrt_sq (show 0 ≤ (4 : ℝ) by norm_num) using 1
    norm_num
  rw [horizontal_length (by norm_num)]
  norm_num [sideLength, sqrt25, sqrt16]

private theorem realizes_cut {u : ℝ} (hu : 2 / 3 ≤ u) (hu_lt : u < 1) :
    0 < fraction u ∧ fraction u < 1 ∧
      HasCut (0, 0) (3, 0) (0, 4) (fraction u) := by
  have hu_pos : 0 < u := by linarith
  have hden := denominator_pos hu
  have hv_pos : 0 < secondSide u := div_pos (by positivity) hden
  have hv_lt : secondSide u < 1 := (div_lt_iff₀ hden).2 (by linarith)
  refine ⟨mul_pos hu_pos hv_pos, mul_lt_one_of_nonneg_of_lt_one_right hu_lt.le hv_pos.le hv_lt, ?_⟩
  refine ⟨u, secondSide u, hu_pos, hu_lt, hv_pos, hv_lt, ?_⟩
  have hfirst : (0, 0) + u • ((3, 0) - (0, 0) : ℝ × ℝ) = (3 * u, 0) := by
    ext <;> simp [smul_eq_mul, mul_comm u]
  have hsecond : (0, 0) + secondSide u • ((0, 4) - (0, 0) : ℝ × ℝ) =
      (0, 4 * secondSide u) := by
    ext <;> simp [smul_eq_mul, mul_comm (secondSide u)]
  dsimp only
  rw [hfirst, hsecond, corner_area (by positivity) (by positivity), full_area,
    horizontal_length (by positivity), vertical_length (by positivity), full_length]
  constructor
  · unfold fraction
    ring
  · have hmul : secondSide u * (12 * u - 4) = 3 * u :=
      div_mul_cancel₀ _ (ne_of_gt hden)
    unfold fraction
    nlinarith only [hmul]

private noncomputable def parameter (i : ℕ) : ℝ :=
  1 - 1 / ((i : ℝ) + 4)

private theorem parameter_bounds (i : ℕ) :
    2 / 3 ≤ parameter i ∧ parameter i < 1 := by
  have hn : 0 ≤ (i : ℝ) := by positivity
  have hpos : 0 < (i : ℝ) + 4 := by linarith
  have hle : 1 / ((i : ℝ) + 4) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hgt := one_div_pos.mpr hpos
  unfold parameter
  constructor <;> linarith

private theorem parameter_strictMono : StrictMono parameter := by
  intro i j hij
  have hlt : (i : ℝ) < j := by exact_mod_cast hij
  have hpos : 0 < (i : ℝ) + 4 := by positivity
  unfold parameter
  apply sub_lt_sub_left
  exact one_div_lt_one_div_of_lt hpos (by linarith)

private theorem manyFractions (n : ℕ) :
    ∃ t : Fin n → ℝ, Function.Injective t ∧
      ∀ i, 0 < t i ∧ t i < 1 ∧ HasCut (0, 0) (3, 0) (0, 4) (t i) := by
  let t : Fin n → ℝ := fun i => fraction (parameter i.val)
  have hmono : StrictMono t := fun i j hij =>
    fraction_lt (parameter_bounds i.val).1 (parameter_strictMono hij)
  exact ⟨t, hmono.injective, fun i =>
    realizes_cut (parameter_bounds i.val).1 (parameter_bounds i.val).2⟩

private theorem triangle_positive : 0 < area (0, 0) (3, 0) (0, 4) := by
  rw [full_area]
  norm_num

end OMA.P_mo_356279

theorem OMA.solution : type_of% @OMA.S_mo_356279.main := by
  exact ⟨(0, 0), (3, 0), (0, 4), OMA.P_mo_356279.triangle_positive,
    OMA.P_mo_356279.manyFractions⟩
