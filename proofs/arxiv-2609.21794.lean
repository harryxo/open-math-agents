import OMAStatements.S_arxiv_2609_21794
import Mathlib

namespace OMA.P_arxiv_2609_21794

open intervalIntegral Set

private theorem chord_integral_le {f : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hconc : ConcaveOn ℝ (Icc 0 1) f)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a < b) :
    (b - a) * (f a + f b) / 2 ≤ ∫ x in a..b, f x := by
  have hwidth : 0 < b - a := sub_pos.mpr hab
  let slope := (f b - f a) / (b - a)
  let chord : ℝ → ℝ := fun x => slope * x + (f a - slope * a)
  have hlinear : Continuous (fun x : ℝ => slope * x) :=
    continuous_const.mul continuous_id
  have hchord_cont : Continuous chord := hlinear.add continuous_const
  have hchord_le : ∀ x ∈ Icc a b, chord x ≤ f x := by
    intro x hx
    let u := (b - x) / (b - a)
    let v := (x - a) / (b - a)
    have hsum : u + v = 1 := by
      dsimp [u, v]
      field_simp [hwidth.ne']
      <;> ring
    have hx_combo : u * a + v * b = x := by
      dsimp [u, v]
      field_simp [hwidth.ne']
      <;> ring
    have hchord_combo : u * f a + v * f b = chord x := by
      dsimp [u, v, chord, slope]
      field_simp [hwidth.ne']
      <;> ring
    have hle := hconc.2 ha hb
      (div_nonneg (sub_nonneg.mpr hx.2) hwidth.le)
      (div_nonneg (sub_nonneg.mpr hx.1) hwidth.le) hsum
    calc
      chord x = u * f a + v * f b := hchord_combo.symm
      _ ≤ f (u * a + v * b) := hle
      _ = f x := congrArg f hx_combo
  have harea : (∫ x in a..b, chord x) = (b - a) * (f a + f b) / 2 := by
    change (∫ x in a..b, slope * x + (f a - slope * a)) = _
    rw [integral_add (hlinear.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), integral_const_mul, integral_id,
      integral_const, smul_eq_mul]
    dsimp [slope]
    field_simp [hwidth.ne']
    <;> ring
  rw [← harea]
  exact integral_mono_on hab.le (hchord_cont.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _) hchord_le

end OMA.P_arxiv_2609_21794

open intervalIntegral Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_21794.main := by
  intro f t hf hconc ht0 ht1 h0 h1
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have hleft := OMA.P_arxiv_2609_21794.chord_integral_le hf hconc
    (show (0 : ℝ) ∈ Icc 0 1 by norm_num) ht ht0
  have hright := OMA.P_arxiv_2609_21794.chord_integral_le hf hconc
    ht (show (1 : ℝ) ∈ Icc 0 1 by norm_num) ht1
  have hsum := add_le_add hleft hright
  rw [integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)] at hsum
  nlinarith only [hsum, mul_nonneg ht0.le h0, mul_nonneg (sub_nonneg.mpr ht1.le) h1]
