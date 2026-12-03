import OMAStatements.S_mo_481790
import Mathlib

namespace OMA.P_mo_481790

open OMA.S_mo_481790 (degree transition stationary probVec)
open scoped BigOperators Matrix

private theorem degree_pos (n : ℕ) (i : Fin n) : 0 < degree n i := by
  unfold degree
  split_ifs <;> norm_num

private theorem degree_le_two (n : ℕ) (i : Fin n) : degree n i ≤ 2 := by
  unfold degree
  split_ifs <;> norm_num

private theorem transition_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ transition n i j := by
  unfold transition
  split_ifs
  · exact inv_nonneg.mpr (degree_pos n i).le
  · exact le_rfl

private theorem weightedRow {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    ∑ j, transition n i j * f j =
      (degree n i)⁻¹ *
        ((if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 0) +
         (if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0)) := by
  classical
  have rightSum :
      (∑ j : Fin n, if i.val + 1 = j.val then f j else 0) =
        if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨i.val + 1, h⟩ : Fin n)]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro he
        exact hj (Fin.ext he.symm)
      · simp
    · apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      have := j.isLt
      omega
  have leftSum :
      (∑ j : Fin n, if j.val + 1 = i.val then f j else 0) =
        if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin n)]
      · rw [if_pos (by change i.val - 1 + 1 = i.val; omega)]
      · intro j _ hj
        rw [if_neg]
        intro he
        apply hj
        apply Fin.ext
        change j.val = i.val - 1
        omega
      · simp
    · apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      omega
  rw [← rightSum, ← leftSum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold transition
  by_cases hr : i.val + 1 = j.val <;> by_cases hl : j.val + 1 = i.val
  · omega
  · simp [hr, hl]
  · simp [hr, hl]
  · simp [hr, hl]

private theorem rowMass {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∑ j, transition n i j = 1 := by
  have h := weightedRow i (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have hi := i.isLt
  by_cases hzero : i.val = 0
  · have hright : 1 < n := by omega
    norm_num [hzero, hright, degree]
  by_cases hlast : i.val + 1 = n
  · have hleft : 0 < i.val := by omega
    have hright : ¬ i.val + 1 < n := by omega
    norm_num [hleft, hright, hlast, degree]
  · have hleft : 0 < i.val := by omega
    have hright : i.val + 1 < n := by omega
    norm_num [hzero, hlast, hleft, hright, degree]

private theorem balance (n : ℕ) (i j : Fin n) :
    stationary n i * transition n i j = stationary n j * transition n j i := by
  have hi := (degree_pos n i).ne'
  have hj := (degree_pos n j).ne'
  unfold stationary transition
  by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val
  · have h' : j.val + 1 = i.val ∨ i.val + 1 = j.val := h.symm
    simp only [if_pos h, if_pos h', div_eq_mul_inv]
    rw [mul_right_comm (degree n i), mul_right_comm (degree n j),
      mul_inv_cancel₀ hi, mul_inv_cancel₀ hj]
  · have h' : ¬ (j.val + 1 = i.val ∨ i.val + 1 = j.val) := fun h' => h h'.symm
    simp [h, h']

private theorem stationaryMass {n : ℕ} (hn : 2 ≤ n) :
    stationary n ᵥ* transition n = stationary n := by
  ext j
  change (∑ i, stationary n i * transition n i j) = stationary n j
  simp_rw [balance n _ j]
  rw [← Finset.mul_sum, rowMass hn, mul_one]

private def sign {n : ℕ} (i : Fin n) : ℝ := (-1) ^ i.val

private theorem signAdjacent {n : ℕ} {i j : Fin n}
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) : sign j = -sign i := by
  unfold sign
  rcases h with h | h
  · rw [← h, pow_succ, mul_neg_one]
  · rw [← h, pow_succ, mul_neg_one, neg_neg]

private theorem transitionSign {n : ℕ} (hn : 2 ≤ n) :
    transition n *ᵥ sign = -sign := by
  ext i
  change (∑ j, transition n i j * sign j) = -sign i
  calc
    _ = ∑ j, transition n i j * -sign i := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val
      · rw [signAdjacent h]
      · simp [transition, h]
    _ = _ := by rw [← Finset.sum_mul, rowMass hn, one_mul]

private theorem stationarySign {n : ℕ} (hn : 2 ≤ n) :
    ∑ j, stationary n j * sign j = 0 := by
  have h := Matrix.dotProduct_mulVec (stationary n) (transition n) sign
  rw [transitionSign hn, stationaryMass hn, dotProduct_neg] at h
  change -(∑ j, stationary n j * sign j) = ∑ j, stationary n j * sign j at h
  linarith

private theorem powerSign {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    (transition n)^t *ᵥ sign = (-1 : ℝ)^t • sign := by
  induction t with
  | zero => rw [pow_zero, Matrix.one_mulVec, pow_zero, one_smul]
  | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        transitionSign hn, smul_neg, pow_succ, mul_neg_one, neg_smul]

private theorem totalVariation {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    1 ≤ ∑ j, |((transition n)^t) ⟨0, by omega⟩ j - stationary n j| := by
  let i : Fin n := ⟨0, by omega⟩
  have ht := congrFun (powerSign hn t) i
  change (∑ j, ((transition n)^t) i j * sign j) = (-1 : ℝ)^t * sign i at ht
  have hi : sign i = 1 := by simp [i, sign]
  rw [hi, mul_one] at ht
  let d : Fin n → ℝ := fun j => ((transition n)^t) i j - stationary n j
  have hs : (∑ j, d j * sign j) = (-1 : ℝ)^t := by
    simp only [d, sub_mul, Finset.sum_sub_distrib, ht, stationarySign hn, sub_zero]
  change 1 ≤ ∑ j, |d j|
  calc
    1 = |∑ j, d j * sign j| := by rw [hs, abs_pow, abs_neg, abs_one, one_pow]
    _ ≤ ∑ j, |d j * sign j| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [abs_mul, sign, abs_pow]

private def endpointWeight (n : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 ∨ i.val + 1 = n then 1 else 0

private theorem endpointRow {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    ∑ j, transition n i j * endpointWeight n j ≤ (1 / 2 : ℝ) := by
  rw [weightedRow]
  have hi := i.isLt
  by_cases hzero : i.val = 0
  · have hr : 1 < n := by omega
    have hnr : ¬ 2 = n := by omega
    norm_num [hzero, hr, degree, endpointWeight, hnr]
  by_cases hlast : i.val + 1 = n
  · have hl : 0 < i.val := by omega
    have hr : ¬ i.val + 1 < n := by omega
    have hnl : ¬ (i.val - 1 = 0 ∨ i.val - 1 + 1 = n) := by omega
    norm_num [hl, hr, hlast, degree, endpointWeight, hnl]
  · have hl : 0 < i.val := by omega
    have hr : i.val + 1 < n := by omega
    have hright : i.val + 1 ≠ 0 := by omega
    have hleft : i.val - 1 + 1 ≠ n := by omega
    simp only [degree, endpointWeight, hzero, hlast, or_self, if_false,
      dif_pos hl, dif_pos hr, hright, hleft, false_or, or_false]
    split_ifs with he₁ he₂ <;> norm_num <;> omega

private theorem transitionBound (n : ℕ) (i j : Fin n) :
    transition n i j ≤ (1 + endpointWeight n i) / 2 := by
  unfold transition endpointWeight degree
  split_ifs <;> norm_num

private theorem twoStepBound {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    ((transition n)^2) i j ≤ (3 / 4 : ℝ) := by
  have hm := rowMass (n := n) (by omega) i
  have he := endpointRow hn i
  rw [pow_two, Matrix.mul_apply]
  calc
    _ ≤ ∑ k, transition n i k * ((1 + endpointWeight n k) / 2) := by
      exact Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (transitionBound n k j) (transition_nonneg n i k)
    _ = ∑ k, (transition n i k + transition n i k * endpointWeight n k) / 2 := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = (1 + ∑ k, transition n i k * endpointWeight n k) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hm]
    _ ≤ _ := by linarith

private theorem euclidean {n : ℕ} (hn : 21 ≤ n) (μ : Fin n → ℝ) (hμ : probVec μ) :
    ∑ j, ((μ ᵥ* (transition n)^2) j - stationary n j)^2 < (9 / 10 : ℝ)^2 := by
  obtain ⟨hμ₀, hμ₁⟩ := hμ
  let ν := μ ᵥ* (transition n)^2
  have hν₀ (j : Fin n) : 0 ≤ ν j := by
    change 0 ≤ ∑ i, μ i * ((transition n)^2) i j
    simp only [pow_two, Matrix.mul_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ₀ i) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (transition_nonneg n i k) (transition_nonneg n k j))
  have hν₁ (j : Fin n) : ν j ≤ (3 / 4 : ℝ) := by
    change (∑ i, μ i * ((transition n)^2) i j) ≤ _
    calc
      _ ≤ ∑ i, μ i * (3 / 4 : ℝ) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (twoStepBound (by omega) i j) (hμ₀ i)
      _ = _ := by rw [← Finset.sum_mul, hμ₁, one_mul]
  have hsum : ∑ j, ν j = 1 := by
    have hm := rowMass (n := n) (by omega)
    change (∑ j, ∑ i, μ i * ((transition n)^2) i j) = 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, pow_two, Matrix.mul_apply]
    have hrow (i : Fin n) : (∑ j, ∑ k, transition n i k * transition n k j) = 1 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hm, mul_one]
      exact hm i
    simp_rw [hrow, mul_one]
    exact hμ₁
  have hD : (20 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (show 20 ≤ n - 1 by omega)
  have hπ₀ (j : Fin n) : 0 ≤ stationary n j := by
    unfold stationary
    exact div_nonneg (degree_pos n j).le (by positivity)
  have hπ₁ (j : Fin n) : stationary n j ≤ (1 / (n - 1 : ℕ) : ℝ) := by
    unfold stationary
    have hd : (0 : ℝ) < (n - 1 : ℕ) := by linarith
    calc
      _ ≤ (2 : ℝ) / (2 * (n - 1 : ℕ)) :=
        div_le_div_of_nonneg_right (degree_le_two n j) (by positivity)
      _ = _ := by ring
  have hsmall : (n : ℝ) * (1 / (n - 1 : ℕ) : ℝ)^2 ≤ 21 / 400 := by
    have hr : (n : ℝ) = (n - 1 : ℕ) + (1 : ℝ) := by
      exact_mod_cast (show n = n - 1 + 1 by omega)
    have hInv : (1 / (n - 1 : ℕ) : ℝ) ≤ 1 / 20 :=
      one_div_le_one_div_of_le (by norm_num) hD
    have hInv₀ : 0 ≤ (1 / (n - 1 : ℕ) : ℝ) := by positivity
    calc
      _ = 1 / (n - 1 : ℕ) + (1 / (n - 1 : ℕ) : ℝ)^2 := by
        rw [hr]
        have hd : (↑(n - 1) : ℝ) ≠ 0 := by linarith
        field_simp
      _ ≤ _ := by nlinarith [mul_le_mul hInv hInv hInv₀ (by norm_num : (0 : ℝ) ≤ 1 / 20)]
  change ∑ j, (ν j - stationary n j)^2 < _
  calc
    _ ≤ ∑ j, ((3 / 4 : ℝ) * ν j + (1 / (n - 1 : ℕ) : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro j _
      nlinarith [mul_nonneg (hν₀ j) (hπ₀ j),
        mul_le_mul_of_nonneg_right (hν₁ j) (hν₀ j),
        mul_le_mul (hπ₁ j) (hπ₁ j) (hπ₀ j) (by positivity)]
    _ = (3 / 4 : ℝ) + (n : ℝ) * (1 / (n - 1 : ℕ) : ℝ)^2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]
      simp
    _ < _ := by linarith

end OMA.P_mo_481790

theorem OMA.solution : type_of% @OMA.S_mo_481790.main := by
  exact ⟨fun _ => OMA.P_mo_481790.totalVariation, fun _ => OMA.P_mo_481790.euclidean⟩
