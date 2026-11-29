import OMAStatements.S_mo_406635
import Mathlib

namespace OMA.P_mo_406635

open Matrix Polynomial OMA.S_mo_406635

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

private def pencil (P : Matrix (Fin n) (Fin n) R) (t : R) :
    Matrix (Fin n) (Fin n) R :=
  1 + (t - 1) • P

private theorem map_pencil (f : R →+* S) (P : Matrix (Fin n) (Fin n) R) (t : R) :
    f.mapMatrix (pencil P t) = pencil (f.mapMatrix P) (f t) := by
  ext i j
  by_cases hij : i = j <;>
    simp [pencil, hij, Matrix.smul_apply, smul_eq_mul]

private theorem pencil_mul (P : Matrix (Fin n) (Fin n) R) (hp : P * P = P) (s t : R) :
    pencil P s * pencil P t = pencil P (s * t) := by
  calc
    _ = 1 + ((t - 1) + (s - 1) + (s - 1) * (t - 1)) • P := by
      simp only [pencil, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.one_mul, Matrix.mul_one, hp, add_smul, mul_comm (s - 1) (t - 1)]
      abel
    _ = _ := by
      unfold pencil
      congr 2
      ring

private def projectorPolynomial (P : Matrix (Fin n) (Fin n) R) : R[X] :=
  (pencil (C.mapMatrix P) X).det

private theorem map_projectorPolynomial (f : R[X] →+* S)
    (P : Matrix (Fin n) (Fin n) R) :
    f (projectorPolynomial P) = (pencil ((f.comp C).mapMatrix P) (f X)).det := by
  rw [projectorPolynomial, RingHom.map_det, map_pencil]
  rfl

-- The two variables are the inner X and the outer X of the iterated polynomial ring.
private theorem polynomial_mul (P : Matrix (Fin n) (Fin n) R) (hp : P * P = P) :
    ((projectorPolynomial P).map (C : R →+* R[X])).comp (C X * X) =
      (projectorPolynomial P).map C * C (projectorPolynomial P) := by
  let f : R[X] →+* R[X][X] := (compRingHom (C X * X)).comp (mapRingHom C)
  let g : R[X] →+* R[X][X] := mapRingHom C
  let h : R[X] →+* R[X][X] := C
  change f (projectorPolynomial P) = g (projectorPolynomial P) * h (projectorPolynomial P)
  have hf : f.comp C = (C : R[X] →+* R[X][X]).comp C := by
    ext r
    simp [f]
  have hg : g.comp C = (C : R[X] →+* R[X][X]).comp C := by
    ext r
    simp [g]
  have hXf : f X = C X * X := by simp [f]
  have hXg : g X = X := by simp [g]
  let Q := ((C : R[X] →+* R[X][X]).comp C).mapMatrix P
  have hQ : Q * Q = Q := by
    exact ((C : R[X] →+* R[X][X]).comp C).mapMatrix.map_mul P P ▸
      congrArg ((C : R[X] →+* R[X][X]).comp C).mapMatrix hp
  simp only [map_projectorPolynomial, hf, hg, hXf, hXg]
  change (pencil Q (C X * X)).det = (pencil Q X).det * (pencil Q (C X)).det
  rw [← Matrix.det_mul, pencil_mul Q hQ, mul_comm (X : R[X][X]) (C (X : R[X]))]

private theorem projectorPolynomial_coeff_mul (P : Matrix (Fin n) (Fin n) R)
    (hp : P * P = P) (i j : ℕ) :
    (projectorPolynomial P).coeff i * (projectorPolynomial P).coeff j =
      if i = j then (projectorPolynomial P).coeff i else 0 := by
  have h := congrArg (fun p : R[X][X] => (p.coeff i).coeff j) (polynomial_mul P hp)
  by_cases hij : i = j
  · subst j
    simpa [comp_C_mul_X_coeff, coeff_mul_C, coeff_map, coeff_C_mul, coeff_X_pow] using h.symm
  · simpa [comp_C_mul_X_coeff, coeff_mul_C, coeff_map, coeff_C_mul, coeff_X_pow, hij, Ne.symm hij] using h.symm

private theorem polynomial_translate (P : Matrix (Fin n) (Fin n) R) :
    (projectorPolynomial P).comp (X + 1) = (-P).charpoly.reverse := by
  change compRingHom (X + 1) (projectorPolynomial P) = _
  rw [map_projectorPolynomial, Matrix.reverse_charpoly]
  have hf : (compRingHom (X + 1)).comp C = (C : R →+* R[X]) := by
    ext r
    simp
  simp [hf, pencil, Matrix.charpolyRev, RingHom.mapMatrix_apply, Matrix.map_neg]

private theorem polynomial_degree (P : Matrix (Fin n) (Fin n) R) :
    (projectorPolynomial P).natDegree ≤ n := by
  nontriviality R
  have h := congrArg (fun p : R[X] => p.comp (X - 1)) (polynomial_translate P)
  have h' : projectorPolynomial P = (-P).charpoly.reverse.comp (X - 1) := by
    simpa [comp_assoc, add_comp, X_comp, one_comp] using h
  rw [h']
  calc
    _ ≤ (-P).charpoly.reverse.natDegree * (X - 1 : R[X]).natDegree := natDegree_comp_le
    _ ≤ n := by
      rw [← C_1, natDegree_X_sub_C, mul_one]
      exact ((-P).charpoly.reverse_natDegree_le).trans (by simp [Matrix.charpoly_natDegree_eq_dim])

private theorem rankCoeff_eq_sum (P : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n) :
    rankCoeff P k =
      ∑ j ∈ Finset.range (n + 1), (projectorPolynomial P).coeff j * (j.choose k : R) := by
  nontriviality R
  have hdegree := polynomial_degree P
  have hsum := (projectorPolynomial P).as_sum_range_C_mul_X_pow' (n := n + 1) (by omega)
  have h := congrArg (fun p : R[X] => (p.comp (X + 1)).coeff k) hsum
  simp only [polynomial_translate, coeff_reverse, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin, revAt_le hk, sum_comp, mul_comp, C_comp, pow_comp, X_comp,
    finsetSum_coeff, coeff_C_mul, coeff_X_add_one_pow] at h
  exact h

private theorem polynomial_coeff_sum (P : Matrix (Fin n) (Fin n) R) :
    ∑ j ∈ Finset.range (n + 1), (projectorPolynomial P).coeff j = 1 := by
  have hdegree := polynomial_degree P
  have hsum := (projectorPolynomial P).as_sum_range_C_mul_X_pow' (n := n + 1) (by omega)
  have h := congrArg (fun p : R[X] => p.eval 1) hsum
  have heval : (projectorPolynomial P).eval 1 = 1 := by
    change evalRingHom 1 (projectorPolynomial P) = 1
    rw [map_projectorPolynomial]
    simp [pencil]
  simpa [heval, eval_finsetSum] using h.symm

private theorem coeff_mul_rankCoeff (P : Matrix (Fin n) (Fin n) R) (hp : P * P = P)
    (i k : ℕ) (hi : i ≤ n) (hk : k ≤ n) :
    (projectorPolynomial P).coeff i * rankCoeff P k =
      (projectorPolynomial P).coeff i * (i.choose k : R) := by
  rw [rankCoeff_eq_sum P k hk, Finset.mul_sum]
  simp_rw [← mul_assoc, projectorPolynomial_coeff_mul P hp i]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    simp [Ne.symm hij]
  · simp [Finset.mem_range, Nat.lt_succ_of_le hi]

private theorem prefix_mul_rankCoeff (P : Matrix (Fin n) (Fin n) R) (hp : P * P = P)
    (k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ Finset.range (k + 1), (projectorPolynomial P).coeff j) * rankCoeff P k =
      (projectorPolynomial P).coeff k := by
  rw [Finset.sum_mul, Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range k,
      (projectorPolynomial P).coeff j * rankCoeff P k = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjk := Finset.mem_range.mp hj
    rw [coeff_mul_rankCoeff P hp j k (by omega) hk, Nat.choose_eq_zero_of_lt hjk]
    simp
  rw [hzero, zero_add, coeff_mul_rankCoeff P hp k k hk hk]
  simp

-- Each step removes the largest remaining coefficient of the multiplicative polynomial.
private theorem remaining_eq_sum (P : Matrix (Fin n) (Fin n) R) (hp : P * P = P)
    (t : ℕ) (ht : t ≤ n + 1) :
    remaining n P t =
      ∑ j ∈ Finset.range (n + 1 - t), (projectorPolynomial P).coeff j := by
  induction t with
  | zero => simpa [remaining] using (polynomial_coeff_sum P).symm
  | succ t ih =>
      have heq : n + 1 - t = (n - t) + 1 := by omega
      have heq' : n + 1 - (t + 1) = n - t := by omega
      rw [remaining, ih (by omega), heq, prefix_mul_rankCoeff P hp (n - t) (by omega),
        heq', Finset.sum_range_succ, add_sub_cancel_right]

private theorem recurrence_eq_coeff (P : Matrix (Fin n) (Fin n) R) (hp : P * P = P)
    (k : ℕ) (hk : k ≤ n) :
    remaining n P (n - k) * rankCoeff P k = (projectorPolynomial P).coeff k := by
  rw [remaining_eq_sum P hp _ (by omega)]
  have heq : n + 1 - (n - k) = k + 1 := by omega
  rw [heq, prefix_mul_rankCoeff P hp k hk]

private theorem projector_mul (n : ℕ) : projector n * projector n = projector n := by
  let f := Ideal.Quotient.mk (projectorIdeal n)
  have hmap : f.mapMatrix (genericMatrix n * genericMatrix n - genericMatrix n) = 0 := by
    ext i j
    change f ((genericMatrix n * genericMatrix n - genericMatrix n) i j) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(i, j), rfl⟩)
  simpa only [map_sub, map_mul, sub_eq_zero, projector, f] using hmap

end

end OMA.P_mo_406635

open OMA.S_mo_406635 OMA.P_mo_406635 in
theorem OMA.solution : type_of% @OMA.S_mo_406635.main := by
  intro n
  have hprojector := projector_mul n
  have hcoeff (k : ℕ) (hk : k ≤ n) :
      rankIdempotent n k = (projectorPolynomial (projector n)).coeff k :=
    recurrence_eq_coeff (projector n) hprojector k hk
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [IsIdempotentElem, hcoeff k hk, projectorPolynomial_coeff_mul (projector n) hprojector]
    simp
  · intro i hi j hj hij
    rw [hcoeff i hi, hcoeff j hj, projectorPolynomial_coeff_mul (projector n) hprojector]
    simp [hij]
  · calc
      _ = ∑ k ∈ Finset.range (n + 1), (projectorPolynomial (projector n)).coeff k := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hcoeff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = 1 := polynomial_coeff_sum (projector n)
