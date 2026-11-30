import OMAStatements.S_mo_168851
import Mathlib

namespace OMA.P_mo_168851

open OMA.S_mo_168851
open Polynomial
open scoped BigOperators

variable {R : Type*} [CommRing R]

private noncomputable def falling (t : R) (k : ℕ) : R[X] :=
  ∏ j ∈ Finset.range k, (Polynomial.X - C ((j : R) * t))

private theorem falling_monic (t : R) (k : ℕ) : (falling t k).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

private theorem falling_degree [Nontrivial R] (t : R) (k : ℕ) :
    (falling t k).natDegree = k := by
  rw [falling, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C]
  simp

private theorem falling_eval (t z : R) (k : ℕ) :
    (falling t k).eval z = ∏ j ∈ Finset.range k, (z - (j : R) * t) := by
  simp [falling, Polynomial.eval_prod]

private theorem falling_shift (t z : R) (k : ℕ) :
    z * (falling t k).eval (z - t) = (z - (k : R) * t) * (falling t k).eval z := by
  simp only [falling_eval]
  calc
    z * (∏ j ∈ Finset.range k, (z - t - (j : R) * t)) =
        ∏ j ∈ Finset.range (k + 1), (z - (j : R) * t) := by
      rw [Finset.prod_range_succ', Nat.cast_zero, zero_mul, sub_zero, mul_comm z]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      push_cast
      ring
    _ = _ := by rw [Finset.prod_range_succ, mul_comm]

private noncomputable def fallingMatrix (t : R) {m : ℕ} (x : Fin m → R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => (falling t j.val).eval (x i)

private theorem det_fallingMatrix [Nontrivial R] (t : R) {m : ℕ} (x : Fin m → R) :
    (fallingMatrix t x).det = V x := by
  rw [fallingMatrix, ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun j => falling t j.val) (fun j => falling_degree t j.val) (fun j => falling_monic t j.val)]
  exact Matrix.det_vandermonde x

theorem identity (n : ℕ) (a t : R) (x : Fin (n + 1) → R) :
    (∏ i : Fin (n + 1), (a - (i.val : R) * t)) * V x =
      ∑ b : Fin (n + 1) → Bool,
        (∏ i : Fin (n + 1), (if b i then x i else a - x i)) *
          V (fun i => if b i then x i - t else x i) := by
  nontriviality R
  let weight (i : Fin (n + 1)) (b : Bool) : R := if b then x i else a - x i
  let point (i : Fin (n + 1)) (b : Bool) : R := if b then x i - t else x i
  let row (i : Fin (n + 1)) (b : Bool) : Fin (n + 1) → R :=
    weight i b • fun j => (falling t j.val).eval (point i b)
  let factor (j : Fin (n + 1)) : R := a - (j.val : R) * t
  -- The weighted pair of evaluations scales the column of each degree.
  have hrows : (fun i => ∑ b : Bool, row i b) =
      fallingMatrix t x * Matrix.diagonal factor := by
    funext i j
    have splitBool (f : Bool → Fin (n + 1) → R) :
        (∑ b : Bool, f b) = f true + f false := by
      simp [Fintype.univ_bool]
    rw [splitBool, Matrix.mul_diagonal]
    change x i * (falling t j.val).eval (x i - t) +
      (a - x i) * (falling t j.val).eval (x i) =
      (falling t j.val).eval (x i) * (a - (j.val : R) * t)
    rw [falling_shift]
    ring
  calc
    _ = Matrix.det (fallingMatrix t x * Matrix.diagonal factor) := by
      rw [Matrix.det_mul, det_fallingMatrix, Matrix.det_diagonal, mul_comm]
    -- Expand multilinearly across the two choices in each row.
    _ = ∑ b : Fin (n + 1) → Bool, Matrix.det (fun i => row i (b i)) := by
      rw [← hrows]
      exact Matrix.detRowAlternating.toMultilinearMap.map_sum row
    _ = _ := by
      refine Finset.sum_congr rfl (fun b _ => ?_)
      calc
        Matrix.det (fun i => row i (b i)) =
            (∏ i, weight i (b i)) * (fallingMatrix t (fun i => point i (b i))).det := by
          exact (Matrix.detRowAlternating (n := Fin (n + 1)) (R := R)).map_smul_univ
            (fun i => weight i (b i)) (fun i j => (falling t j.val).eval (point i (b i)))
        _ = _ := by rw [det_fallingMatrix]

end OMA.P_mo_168851

theorem OMA.solution : type_of% @OMA.S_mo_168851.main := by
  intro R _ n X t x
  exact OMA.P_mo_168851.identity n X t x
