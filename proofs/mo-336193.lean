import OMAStatements.S_mo_336193
import Mathlib

open scoped Matrix Matrix.Norms.Elementwise

namespace OMA.P_mo_336193

open OMA.S_mo_336193

private theorem parts_add {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    unitaryPart M + hermitianPart M = M := by
  rw [unitaryPart, hermitianPart, ← smul_add]
  have h : (M - Mᴴ) + (M + Mᴴ) = (2 : ℝ) • M := by
    rw [two_smul]
    abel
  rw [h, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

private theorem adjoint_unitaryPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (unitaryPart M)ᴴ = -unitaryPart M := by
  simp only [unitaryPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    star_trivial, Matrix.conjTranspose_conjTranspose, smul_sub]
  abel

private theorem adjoint_hermitianPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (hermitianPart M)ᴴ = hermitianPart M := by
  simp [hermitianPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]

private theorem adjoint_commutator {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    (matrixCommutator M N)ᴴ = -matrixCommutator Mᴴ Nᴴ := by
  simp [matrixCommutator, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, neg_sub]

private theorem derivative_parts {d n : ℕ} {U : Set (Coordinates d)}
    {f : Coordinates d → Matrix (Fin n) (Fin n) ℂ} {x v : Coordinates d}
    (hU : UniqueDiffWithinAt ℝ U x) (hf : DifferentiableWithinAt ℝ f U x) :
    fderivWithin ℝ (fun y => unitaryPart (f y)) U x v = unitaryPart (fderivWithin ℝ f U x v) ∧
    fderivWithin ℝ (fun y => hermitianPart (f y)) U x v = hermitianPart (fderivWithin ℝ f U x v) := by
  have h := hf.hasFDerivWithinAt
  constructor
  · have hd := ((h.sub h.star).const_smul (1 / 2 : ℝ)).fderivWithin hU
    change fderivWithin ℝ (fun y => unitaryPart (f y)) U x = _ at hd
    rw [hd] <;> rfl
  · have hd := ((h.add h.star).const_smul (1 / 2 : ℝ)).fderivWithin hU
    change fderivWithin ℝ (fun y => hermitianPart (f y)) U x = _ at hd
    rw [hd] <;> rfl

private theorem exteriorDerivative_parts {d n : ℕ} {U : Set (Coordinates d)}
    {A : Coefficients d n} {x : Coordinates d} (hU : IsOpen U) (hx : x ∈ U)
    (hA : ∀ i, DifferentiableOn ℝ (A i) U) (i j : Fin d) :
    exteriorDerivative U (fun k y => unitaryPart (A k y)) x i j =
        unitaryPart (exteriorDerivative U A x i j) ∧
    exteriorDerivative U (fun k y => hermitianPart (A k y)) x i j =
        hermitianPart (exteriorDerivative U A x i j) := by
  have hi := derivative_parts (v := Pi.single j 1) (hU.uniqueDiffWithinAt hx) (hA i x hx)
  have hj := derivative_parts (v := Pi.single i 1) (hU.uniqueDiffWithinAt hx) (hA j x hx)
  constructor
  · simp only [exteriorDerivative, hi.1, hj.1]
    simp only [unitaryPart, Matrix.conjTranspose_sub, smul_sub]
    abel
  · simp only [exteriorDerivative, hi.2, hj.2]
    simp only [hermitianPart, Matrix.conjTranspose_sub, smul_add, smul_sub]
    abel

private theorem add_eq_zero_iff_parts {n : ℕ} {K L : Matrix (Fin n) (Fin n) ℂ}
    (hK : Kᴴ = -K) (hL : Lᴴ = L) : K + L = 0 ↔ K = 0 ∧ L = 0 := by
  constructor
  · intro h
    have h' : -K + L = 0 := by
      simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_zero, hK, hL]
        using congrArg Matrix.conjTranspose h
    have heq : K = -K := add_right_cancel (h.trans h'.symm)
    have h2 : (2 : ℝ) • K = 0 := by
      rw [two_smul]
      calc
        K + K = -K + K := congrArg (fun M => M + K) heq
        _ = 0 := neg_add_cancel K
    have hK0 := (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp h2
    exact ⟨hK0, by simpa only [hK0, zero_add] using h⟩
  · rintro ⟨rfl, rfl⟩
    exact zero_add 0

private theorem pointwise_flatness {d n : ℕ} {U : Set (Coordinates d)}
    {A : Coefficients d n} {x : Coordinates d} (hU : IsOpen U) (hx : x ∈ U)
    (hA : ∀ i, DifferentiableOn ℝ (A i) U) (i j : Fin d) :
    let B : Coefficients d n := fun k y => unitaryPart (A k y)
    let φ : Coefficients d n := fun k y => hermitianPart (A k y)
    curvature U A x i j = 0 ↔
      curvature U B x i j + matrixCommutator (φ i x) (φ j x) = 0 ∧
      covariantExteriorDerivative U B φ x i j = 0 := by
  let B : Coefficients d n := fun k y => unitaryPart (A k y)
  let φ : Coefficients d n := fun k y => hermitianPart (A k y)
  change curvature U A x i j = 0 ↔
    curvature U B x i j + matrixCommutator (φ i x) (φ j x) = 0 ∧
    covariantExteriorDerivative U B φ x i j = 0
  have hParts := exteriorDerivative_parts hU hx hA i j
  have hB : exteriorDerivative U B x i j = unitaryPart (exteriorDerivative U A x i j) := hParts.1
  have hφ : exteriorDerivative U φ x i j = hermitianPart (exteriorDerivative U A x i j) := hParts.2
  have hSum (k : Fin d) : B k x + φ k x = A k x := parts_add _
  have hCurvature : curvature U A x i j =
      (curvature U B x i j + matrixCommutator (φ i x) (φ j x)) +
        covariantExteriorDerivative U B φ x i j := by
    simp only [curvature, covariantExteriorDerivative, hB, hφ]
    calc
      exteriorDerivative U A x i j + matrixCommutator (A i x) (A j x) =
          (unitaryPart (exteriorDerivative U A x i j) +
            hermitianPart (exteriorDerivative U A x i j)) +
            matrixCommutator (B i x + φ i x) (B j x + φ j x) := by
        rw [parts_add, hSum i, hSum j]
      _ = _ := by unfold matrixCommutator; noncomm_ring
  have hBstar (k : Fin d) : (B k x)ᴴ = -B k x := adjoint_unitaryPart _
  have hφstar (k : Fin d) : (φ k x)ᴴ = φ k x := adjoint_hermitianPart _
  have hSkew : (curvature U B x i j + matrixCommutator (φ i x) (φ j x))ᴴ =
      -(curvature U B x i j + matrixCommutator (φ i x) (φ j x)) := by
    simp only [curvature, Matrix.conjTranspose_add, hB, adjoint_unitaryPart,
      adjoint_commutator, hBstar, hφstar]
    simp only [matrixCommutator, neg_mul, mul_neg, neg_neg]
    abel
  have hHermitian : (covariantExteriorDerivative U B φ x i j)ᴴ =
      covariantExteriorDerivative U B φ x i j := by
    simp only [covariantExteriorDerivative, Matrix.conjTranspose_add, hφ, adjoint_hermitianPart,
      adjoint_commutator, hBstar, hφstar]
    simp only [matrixCommutator, neg_mul, mul_neg]
    abel
  rw [hCurvature]
  exact add_eq_zero_iff_parts hSkew hHermitian

end OMA.P_mo_336193

open OMA.P_mo_336193

theorem OMA.solution : type_of% @OMA.S_mo_336193.main := by
  intro d n U hU A hSmooth
  have hA (i : Fin d) : DifferentiableOn ℝ (A i) U :=
    (hSmooth i).differentiableOn (by simp)
  constructor
  · intro h
    exact ⟨fun x hx i j => ((pointwise_flatness hU hx hA i j).1 (h x hx i j)).1,
      fun x hx i j => ((pointwise_flatness hU hx hA i j).1 (h x hx i j)).2⟩
  · rintro ⟨hB, hφ⟩ x hx i j
    exact (pointwise_flatness hU hx hA i j).2 ⟨hB x hx i j, hφ x hx i j⟩
