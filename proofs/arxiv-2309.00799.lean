import OMAStatements.S_arxiv_2309_00799
import Mathlib

namespace OMA.P_arxiv_2309_00799

open OMA.S_arxiv_2309_00799

private theorem intersections (w : ℂ) (hw : w ^ 2 ≠ 1) (p : Point) :
    ((line41 w p = 0 ∧ line12 w p = 0) ↔ p = (-1, 1 + w)) ∧
    ((line12 w p = 0 ∧ line23 w p = 0) ↔ p = (1, w - 1)) ∧
    ((line23 w p = 0 ∧ line34 w p = 0) ↔ p = (-1, -w - 1)) ∧
    ((line34 w p = 0 ∧ line41 w p = 0) ↔ p = (1, 1 - w)) := by
  have hplus : w + 1 ≠ 0 := by
    intro h
    apply hw
    linear_combination (w - 1) * h
  have hminus : w - 1 ≠ 0 := by
    intro h
    apply hw
    linear_combination (w + 1) * h
  rcases p with ⟨z, u⟩
  simp only [line12, line23, line34, line41, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨h41, h12⟩
      have hf : (w - 1) * (z + 1) = 0 := by linear_combination h41 - h12
      have hz : z = -1 := by linear_combination (mul_eq_zero.mp hf).resolve_left hminus
      exact ⟨hz, by linear_combination h12 - hz⟩
    · rintro ⟨rfl, rfl⟩
      constructor <;> ring
  · constructor
    · rintro ⟨h12, h23⟩
      have hf : (w + 1) * (z - 1) = 0 := by linear_combination h12 - h23
      have hz : z = 1 := by linear_combination (mul_eq_zero.mp hf).resolve_left hplus
      exact ⟨hz, by linear_combination h12 - hz⟩
    · rintro ⟨rfl, rfl⟩
      constructor <;> ring
  · constructor
    · rintro ⟨h23, h34⟩
      have hf : (w - 1) * (z + 1) = 0 := by linear_combination h34 - h23
      have hz : z = -1 := by linear_combination (mul_eq_zero.mp hf).resolve_left hminus
      exact ⟨hz, by linear_combination h34 + hz⟩
    · rintro ⟨rfl, rfl⟩
      constructor <;> ring
  · constructor
    · rintro ⟨h34, h41⟩
      have hf : (w + 1) * (z - 1) = 0 := by linear_combination h41 - h34
      have hz : z = 1 := by linear_combination (mul_eq_zero.mp hf).resolve_left hplus
      exact ⟨hz, by linear_combination h34 + hz⟩
    · rintro ⟨rfl, rfl⟩
      constructor <;> ring

private theorem indeterminate_at (w z : ℂ) (hz : z ^ 2 = 1) :
    Indeterminate w (z, w * z - 1) := by
  unfold Indeterminate forwardDen forwardNumZ forwardNumU
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -2 * hz
  · ring
  · linear_combination 2 * hz

private theorem invariant (w : ℂ) (p q : Point) (hs : Step w p q)
    (hdet : forwardDen w p ≠ 0) (hp : lineDen w p ≠ 0) (hq : lineDen w q ≠ 0) :
    lineRatio w q = lineRatio w p := by
  rcases hs with ⟨hzStep, huStep⟩
  have hz : q.1 * forwardDen w p = forwardNumZ w p := by
    unfold forwardDen forwardNumZ
    linear_combination hzStep + p.1 * huStep
  have hu : q.2 * forwardDen w p = forwardNumU w p := by
    unfold forwardDen forwardNumU
    linear_combination (1 - p.2) * huStep - (w - 2 * p.1) * hzStep
  let left := 2 * p.1 - (1 - p.2 + w * p.1)
  let right := 2 * p.1 + (1 - p.2 + w * p.1)
  have h12 : line12 w q * forwardDen w p = line12 w p * right := by
    unfold line12 forwardDen forwardNumZ forwardNumU right at *
    linear_combination hu + hz
  have h34 : line34 w q * forwardDen w p = -(line34 w p * left) := by
    unfold line34 forwardDen forwardNumZ forwardNumU left at *
    linear_combination hu - hz
  have h23 : line23 w q * forwardDen w p = -(line23 w p * line41 w p) := by
    unfold line23 line41 forwardDen forwardNumZ forwardNumU at *
    linear_combination hu - w * hz
  have h41 : line41 w q * forwardDen w p = left * right := by
    unfold line41 forwardDen forwardNumZ forwardNumU left right at *
    linear_combination hu + w * hz
  have hnum : (line12 w q * line34 w q) * forwardDen w p ^ 2 =
      -(line12 w p * line34 w p) * (left * right) := calc
    _ = (line12 w q * forwardDen w p) * (line34 w q * forwardDen w p) := by ring
    _ = _ := by rw [h12, h34]; ring
  have hden : lineDen w q * forwardDen w p ^ 2 = -lineDen w p * (left * right) := calc
    _ = (line23 w q * forwardDen w p) * (line41 w q * forwardDen w p) := by
      unfold lineDen
      ring
    _ = _ := by rw [h23, h41]; unfold lineDen; ring
  unfold lineRatio
  apply (div_eq_div_iff hq hp).2
  apply mul_right_cancel₀ (pow_ne_zero 2 hdet)
  calc
    _ = ((line12 w q * line34 w q) * forwardDen w p ^ 2) * lineDen w p := by ring
    _ = (line12 w p * line34 w p) * (lineDen w q * forwardDen w p ^ 2) := by
      rw [hnum, hden]
      ring
    _ = _ := by ring

private theorem nonconstant (w : ℂ) (hw : w ^ 2 ≠ 1) :
    ∃ p q : Point, lineDen w p ≠ 0 ∧ lineDen w q ≠ 0 ∧ lineRatio w p ≠ lineRatio w q := by
  refine ⟨(0, 0), (0, 2), ?_, ?_, ?_⟩
  · norm_num [lineDen, line23, line41]
  · norm_num [lineDen, line23, line41]
  · intro heq
    apply hw
    have h0 : lineRatio w (0, 0) = w ^ 2 := by
      simp [lineRatio, lineDen, line12, line23, line34, line41]
      ring
    have h2 : lineRatio w (0, 2) = (4 - w ^ 2) / 3 := by
      norm_num [lineRatio, lineDen, line12, line23, line34, line41]
      ring
    rw [h0, h2] at heq
    linear_combination (3 / 4 : ℂ) * heq

end OMA.P_arxiv_2309_00799

open OMA.P_arxiv_2309_00799 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_00799.main := by
  intro w hw
  dsimp only
  refine ⟨intersections w hw, ⟨?_, ?_, ?_, ?_⟩, invariant w, nonconstant w hw⟩
  all_goals first
    | simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        indeterminate_at w (1 : ℂ) (by norm_num)
    | simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        indeterminate_at w (-1 : ℂ) (by norm_num)
