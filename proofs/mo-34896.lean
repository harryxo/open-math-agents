import OMAStatements.S_mo_34896
import Mathlib

open Finset

namespace OMA.P_mo_34896

private theorem antisymmetric_sum {n : ℕ} (w : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (hw : ∀ i j, w j i = -w i j) :
    (∑ i, ∑ j, w i j * (x i - x j)) = 2 * ∑ i, (∑ j, w i j) * x i := by
  have hflip : (∑ i, ∑ j, w i j * x j) = -(∑ i, ∑ j, w i j * x i) := by
    calc
      (∑ i, ∑ j, w i j * x j) = ∑ i, ∑ j, w j i * x i := sum_comm
      _ = -(∑ i, ∑ j, w i j * x i) := by
        simp only [← sum_neg_distrib]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [hw i j, neg_mul]
  simp only [mul_sub, sum_sub_distrib, hflip, sum_mul]
  ring

private def compareSign {n : ℕ} (i j : Fin n) : ℝ :=
  (if j < i then 1 else 0) - (if i < j then 1 else 0)

private theorem sign_swap {n : ℕ} (i j : Fin n) : compareSign j i = -compareSign i j := by
  unfold compareSign
  ring

private theorem abs_as_signed_diff {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) (i j : Fin n) :
    |x i - x j| = compareSign i j * (x i - x j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [compareSign, if_neg (not_lt_of_ge hij.le), if_pos hij,
      abs_of_nonpos (sub_nonpos.mpr (hx hij.le))]
    ring
  · simp [compareSign]
  · rw [compareSign, if_pos hji, if_neg (not_lt_of_ge hji.le),
      abs_of_nonneg (sub_nonneg.mpr (hx hji.le))]
    ring

private theorem row_sum {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (∑ j : Fin n, ((i : ℝ) - (j : ℝ))) =
      (n : ℝ) / 2 * (∑ j, compareSign i j) := by
  have hidx : (∑ j : Fin n, (j : ℝ)) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) (sum_range_id_mul_two n)
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n)] at h
    rw [Finset.sum_range] at h
    simpa only [Nat.cast_one] using h
  have hi : (i : ℕ) ≤ n - 1 := by omega
  have hsign : (∑ j, compareSign i j) = (i : ℝ) - ((n : ℝ) - 1 - (i : ℝ)) := by
    simp [compareSign, sum_sub_distrib, Finset.filter_gt_eq_Iio, Finset.filter_lt_eq_Ioi,
      Fin.card_Iio, Fin.card_Ioi, Nat.cast_sub hi, Nat.cast_sub (by omega : 1 ≤ n)]
  rw [sum_sub_distrib, hsign]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith only [hidx]

/- On a sorted list, the distance sum is a linear functional whose coefficients are
   proportional to the centered coordinates of an arithmetic progression. -/
private theorem weighted_distances {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : Monotone x) :
    (∑ i : Fin n, ∑ j : Fin n, ((i : ℝ) - (j : ℝ)) * (x i - x j)) =
      (n : ℝ) / 2 * (∑ i, ∑ j, |x i - x j|) := by
  simp_rw [abs_as_signed_diff hx]
  rw [antisymmetric_sum (fun i j : Fin n => (i : ℝ) - (j : ℝ)) x
      (fun i j => by ring), antisymmetric_sum compareSign x sign_swap]
  simp_rw [row_sum hn, mul_assoc, ← Finset.mul_sum]
  ring

private theorem perm_sum {n : ℕ} (e : Equiv.Perm (Fin n)) (F : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, F (e i) (e j)) = ∑ i, ∑ j, F i j := by
  calc
    (∑ i, ∑ j, F (e i) (e j)) = ∑ i, ∑ j, F (e i) j :=
      sum_congr rfl fun i _ => Equiv.sum_comp e (F (e i))
    _ = _ := Equiv.sum_comp e (fun i => ∑ j, F i j)

theorem progression_minimal (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ) (t : ℝ)
    (h : (∑ i, ∑ j, |x i - x j|) =
      (∑ i : Fin n, ∑ j : Fin n, |t * (i : ℝ) - t * (j : ℝ)|)) :
    (∑ i : Fin n, ∑ j : Fin n, (t * (i : ℝ) - t * (j : ℝ)) ^ 2) ≤
      ∑ i, ∑ j, (x i - x j) ^ 2 := by
  let e := Tuple.sort x
  let y := x ∘ e
  let a : Fin n → ℝ := fun i => |t| * (i : ℝ)
  have hy : Monotone y := Tuple.monotone_sort x
  have ha : Monotone a := fun i j hij =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (abs_nonneg t)
  have hdist (i j : Fin n) : |a i - a j| = |t * (i : ℝ) - t * (j : ℝ)| := by
    dsimp [a]
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_abs]
  have hsquares (i j : Fin n) :
      (a i - a j) ^ 2 = (t * (i : ℝ) - t * (j : ℝ)) ^ 2 := by
    dsimp [a]
    rw [← mul_sub, ← mul_sub, mul_pow, mul_pow, sq_abs]
  have hsame : (∑ i, ∑ j, |y i - y j|) = ∑ i, ∑ j, |a i - a j| := by
    simp_rw [hdist]
    exact (perm_sum e (fun i j => |x i - x j|)).trans h
  have hweighted := (weighted_distances (by omega : 0 < n) y hy).trans
    ((congrArg ((n : ℝ) / 2 * ·) hsame).trans
      (weighted_distances (by omega : 0 < n) a ha).symm)
  have hlin (v : Fin n → ℝ) : (∑ i, ∑ j, (a i - a j) * (v i - v j)) =
      |t| * ∑ i : Fin n, ∑ j : Fin n, ((i : ℝ) - (j : ℝ)) * (v i - v j) := by
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp [a]
    ring
  have hcross : (∑ i, ∑ j, (a i - a j) * (y i - y j)) = ∑ i, ∑ j, (a i - a j) ^ 2 := by
    simp only [pow_two]
    rw [hlin y, hlin a, hweighted]
  have hdiff : (∑ i, ∑ j, ((y i - y j) - (a i - a j)) ^ 2) =
      (∑ i, ∑ j, (y i - y j) ^ 2) - 2 * (∑ i, ∑ j, (a i - a j) * (y i - y j)) +
        ∑ i, ∑ j, (a i - a j) ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have hnonneg : 0 ≤ ∑ i, ∑ j, ((y i - y j) - (a i - a j)) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  rw [hdiff, hcross] at hnonneg
  have hmin : (∑ i, ∑ j, (a i - a j) ^ 2) ≤ ∑ i, ∑ j, (y i - y j) ^ 2 := by
    linarith
  simp_rw [hsquares] at hmin
  exact hmin.trans_eq (perm_sum e (fun i j => (x i - x j) ^ 2))

end OMA.P_mo_34896

theorem OMA.solution : type_of% @OMA.S_mo_34896.main := by
  exact OMA.P_mo_34896.progression_minimal
