import OMAStatements.S_mo_248757
import Mathlib

namespace OMA.P_mo_248757

open MeasureTheory OMA.S_mo_248757

private def absent {m n : ℕ} (a : Fin n → Fin m) (i : Fin m) : ℝ :=
  if ∃ j, a j = i then 0 else 1

private theorem absent_nonneg {m n : ℕ} (a : Fin n → Fin m) (i : Fin m) :
    0 ≤ absent a i := by
  unfold absent
  split <;> norm_num

private theorem loss_le_sum_absent {d m n : ℕ} (v : Fin m → Fin d → ℝ)
    (hvol : 0 < volume (convexHull ℝ (Set.range v))) (a : Fin n → Fin m) :
    missingFraction v a ≤ ∑ i, absent a i := by
  classical
  by_cases covers : ∀ i, ∃ j, a j = i
  · have sameHullPoints : Set.range (v ∘ a) = Set.range v := by
      ext z
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨a j, rfl⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := covers i
        exact ⟨j, congrArg v hj⟩
    simp only [missingFraction, sameHullPoints, Set.diff_self, measure_empty, ENNReal.toReal_zero,
      zero_div]
    exact Finset.sum_nonneg fun i _ => absent_nonneg a i
  · obtain ⟨i, hi⟩ := not_forall.mp covers
    let K := convexHull ℝ (Set.range v)
    have hfinite : volume K ≠ ⊤ :=
      ((Set.finite_range v).isCompact_convexHull ℝ).measure_ne_top
    have hpositive : 0 < (volume K).toReal := ENNReal.toReal_pos hvol.ne' hfinite
    calc
      missingFraction v a ≤ 1 := by
        apply (div_le_one hpositive).2
        exact ENNReal.toReal_mono hfinite (measure_mono Set.diff_subset)
      _ = absent a i := by simp [absent, hi]
      _ ≤ ∑ i, absent a i :=
        Finset.single_le_sum (fun j _ => absent_nonneg a j) (Finset.mem_univ i)

private theorem sum_weights_absent {m n : ℕ} (p : Fin m → ℝ)
    (hp : (∑ i, p i) = 1) (i : Fin m) :
    (∑ a : Fin n → Fin m, (∏ j, p (a j)) * absent a i) = (1 - p i) ^ n := by
  let q : Fin m → ℝ := fun j => if j = i then 0 else p j
  have hq : (∑ j, q j) = 1 - p i := by
    calc
      (∑ j, q j) = ∑ j : Fin m, (p j - if j = i then p i else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = i
        · subst j
          simp [q]
        · simp [q, h]
      _ = 1 - p i := by
        rw [Finset.sum_sub_distrib, hp]
        simp
  calc
    (∑ a : Fin n → Fin m, (∏ j, p (a j)) * absent a i) =
        ∑ a : Fin n → Fin m, ∏ j, q (a j) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases hits : ∃ j, a j = i
      · obtain ⟨j, hj⟩ := hits
        have hz : (∏ j, q (a j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [q, hj])
        simp [hz, absent, show ∃ t, a t = i from ⟨j, hj⟩]
      · have avoids (j : Fin n) : a j ≠ i := fun hj => hits ⟨j, hj⟩
        simp [absent, hits, q, avoids]
    _ = (∑ j, q j) ^ n := (Fintype.sum_pow q n).symm
    _ = (1 - p i) ^ n := by rw [hq]

theorem expectation_bound (d m n : ℕ) (v : Fin m → Fin d → ℝ) (p : Fin m → ℝ)
    (hvol : 0 < volume (convexHull ℝ (Set.range v)))
    (hpos : ∀ i, 0 < p i) (hp : (∑ i, p i) = 1) :
    (∑ a : Fin n → Fin m, (∏ j, p (a j)) * missingFraction v a) ≤
      ∑ i, (1 - p i) ^ n := by
  calc
    _ ≤ ∑ a : Fin n → Fin m, (∏ j, p (a j)) * ∑ i, absent a i := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (loss_le_sum_absent v hvol a)
        (Finset.prod_nonneg fun j _ => (hpos (a j)).le)
    _ = ∑ i : Fin m, ∑ a : Fin n → Fin m, (∏ j, p (a j)) * absent a i := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ i : Fin m, (1 - p i) ^ n :=
      Finset.sum_congr rfl fun i _ => sum_weights_absent (n := n) p hp i

end OMA.P_mo_248757

theorem OMA.solution : type_of% @OMA.S_mo_248757.main := by
  intro d m n v p _ _ hvol hpos hp
  exact OMA.P_mo_248757.expectation_bound d m n v p hvol hpos hp
