import OMAStatements.S_mo_182929
import Mathlib

/-!
Proof via the classical Hlawka identity: with A, B, C, D the values of the square root of q at
x, y, z, x + y + z and P, Q, R its values at x + y, y + z, z + x, the quadratic identity
A^2 + B^2 + C^2 + D^2 = P^2 + Q^2 + R^2 gives
(A + B + C + D) (A + B + C + D - P - Q - R) = sum of three products (A + B - P) (C + D - P),
each nonpositive by the reverse triangle inequality for the Lorentz form on the future cone.
-/

namespace OMA.P_mo_182929

open OMA.S_mo_182929

theorem q_nonneg {m : ℕ} {x : ℝ × EuclideanSpace ℝ (Fin m)} (hx : x ∈ K m) : 0 ≤ q m x := by
  simp only [K, Set.mem_setOf_eq] at hx
  unfold q
  have := norm_nonneg x.2
  nlinarith

theorem K_add {m : ℕ} {x y : ℝ × EuclideanSpace ℝ (Fin m)} (hx : x ∈ K m) (hy : y ∈ K m) :
    x + y ∈ K m := by
  simp only [K, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add] at *
  linarith [norm_add_le x.2 y.2]

theorem q_add {m : ℕ} (x y : ℝ × EuclideanSpace ℝ (Fin m)) :
    q m (x + y) = q m x + q m y + 2 * (x.1 * y.1 - inner ℝ x.2 y.2) := by
  simp only [q, Prod.fst_add, Prod.snd_add]
  rw [norm_add_sq_real]
  ring

theorem key {m : ℕ} {x y : ℝ × EuclideanSpace ℝ (Fin m)} (hx : x ∈ K m) (hy : y ∈ K m) :
    Real.sqrt (q m x) * Real.sqrt (q m y) ≤ x.1 * y.1 - inner ℝ x.2 y.2 := by
  have hqx := q_nonneg hx
  simp only [K, Set.mem_setOf_eq] at hx hy
  have ha := norm_nonneg x.2
  have hb := norm_nonneg y.2
  have hab : ‖x.2‖ * ‖y.2‖ ≤ x.1 * y.1 := mul_le_mul hx hy hb (le_trans ha hx)
  have h0 : 0 ≤ x.1 * y.1 - ‖x.2‖ * ‖y.2‖ := by linarith
  have hin := real_inner_le_norm x.2 y.2
  rw [← Real.sqrt_mul hqx]
  calc Real.sqrt (q m x * q m y) ≤ Real.sqrt ((x.1 * y.1 - ‖x.2‖ * ‖y.2‖) ^ 2) := by
        apply Real.sqrt_le_sqrt
        unfold q
        nlinarith [sq_nonneg (‖x.2‖ * y.1 - ‖y.2‖ * x.1)]
    _ = x.1 * y.1 - ‖x.2‖ * ‖y.2‖ := Real.sqrt_sq h0
    _ ≤ x.1 * y.1 - inner ℝ x.2 y.2 := by linarith

theorem rev_tri {m : ℕ} {x y : ℝ × EuclideanSpace ℝ (Fin m)} (hx : x ∈ K m) (hy : y ∈ K m) :
    Real.sqrt (q m x) + Real.sqrt (q m y) ≤ Real.sqrt (q m (x + y)) := by
  have hqx := q_nonneg hx
  have hqy := q_nonneg hy
  have hk := key hx hy
  rw [Real.le_sqrt (by positivity) (q_nonneg (K_add hx hy)), q_add, add_sq,
    Real.sq_sqrt hqx, Real.sq_sqrt hqy]
  linarith

theorem quad_id {m : ℕ} (x y z : ℝ × EuclideanSpace ℝ (Fin m)) :
    q m x + q m y + q m z + q m (x + y + z) = q m (x + y) + q m (y + z) + q m (z + x) := by
  rw [q_add (x + y) z, q_add x y, q_add y z, q_add z x]
  simp only [Prod.fst_add, Prod.snd_add, inner_add_left]
  rw [real_inner_comm x.2 z.2]
  ring

theorem hlawka : ∀ (m : ℕ) (x y z : ℝ × EuclideanSpace ℝ (Fin m)),
    x ∈ K m → y ∈ K m → z ∈ K m →
    Real.sqrt (q m x) + Real.sqrt (q m y) + Real.sqrt (q m z) + Real.sqrt (q m (x + y + z)) ≤
      Real.sqrt (q m (x + y)) + Real.sqrt (q m (y + z)) + Real.sqrt (q m (z + x)) := by
  intro m x y z hx hy hz
  have hxy := K_add hx hy
  have hyz := K_add hy hz
  have hzx := K_add hz hx
  have hxyz := K_add hxy hz
  have e1 := rev_tri hx hy
  have e2 := rev_tri hy hz
  have e3 := rev_tri hz hx
  have e4 := rev_tri hxy hz
  have e5 : Real.sqrt (q m (y + z)) + Real.sqrt (q m x) ≤ Real.sqrt (q m (x + y + z)) := by
    have := rev_tri hyz hx
    rwa [show y + z + x = x + y + z by abel] at this
  have e6 : Real.sqrt (q m (z + x)) + Real.sqrt (q m y) ≤ Real.sqrt (q m (x + y + z)) := by
    have := rev_tri hzx hy
    rwa [show z + x + y = x + y + z by abel] at this
  have qi := quad_id x y z
  rw [← Real.sq_sqrt (q_nonneg hx), ← Real.sq_sqrt (q_nonneg hy), ← Real.sq_sqrt (q_nonneg hz),
    ← Real.sq_sqrt (q_nonneg hxyz), ← Real.sq_sqrt (q_nonneg hxy), ← Real.sq_sqrt (q_nonneg hyz),
    ← Real.sq_sqrt (q_nonneg hzx)] at qi
  set A := Real.sqrt (q m x)
  set B := Real.sqrt (q m y)
  set C := Real.sqrt (q m z)
  set D := Real.sqrt (q m (x + y + z))
  set P := Real.sqrt (q m (x + y))
  set Q := Real.sqrt (q m (y + z))
  set R := Real.sqrt (q m (z + x))
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have iden : (A + B + C + D) * (A + B + C + D - P - Q - R) =
      (A + B - P) * (C + D - P) + (B + C - Q) * (A + D - Q) + (C + A - R) * (B + D - R) := by
    nlinarith [qi]
  have t1 : (A + B - P) * (C + D - P) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have t2 : (B + C - Q) * (A + D - Q) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have t3 : (C + A - R) * (B + D - R) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  by_contra hcon
  rw [not_le] at hcon
  have hS : 0 < A + B + C + D := by
    have : 0 ≤ P := Real.sqrt_nonneg _
    have : 0 ≤ Q := Real.sqrt_nonneg _
    have : 0 ≤ R := Real.sqrt_nonneg _
    linarith
  have : 0 < (A + B + C + D) * (A + B + C + D - P - Q - R) := mul_pos hS (by linarith)
  linarith

end OMA.P_mo_182929

theorem OMA.solution : type_of% @OMA.S_mo_182929.main := OMA.P_mo_182929.hlawka
