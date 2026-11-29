import OMAStatements.S_mo_402809
import Mathlib

open scoped Matrix ComplexOrder
open OMA.S_mo_402809

namespace OMA.P_mo_402809

variable {L : ℕ}

private theorem sign_sq (i : HarmonicIndex L) : orderSign i * orderSign i = 1 := by
  unfold orderSign
  rw [← mul_pow]
  norm_num

private def orderEquiv (L : ℕ) : HarmonicIndex L ≃ HarmonicIndex L := by
  have h : Function.Involutive (@reverseOrder L) := by
    rintro ⟨l, m⟩
    simp [reverseOrder]
  exact ⟨reverseOrder, reverseOrder, h, h⟩

private noncomputable def signedConj (A : HarmonicMatrix L) : HarmonicMatrix L :=
  Matrix.of fun i j => orderSign i * orderSign j * star (A i j)

private theorem signedConj_one : signedConj (1 : HarmonicMatrix L) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [signedConj, sign_sq]
  · simp [signedConj, Matrix.one_apply, h]

private theorem signedConj_mul (A B : HarmonicMatrix L) :
    signedConj A * signedConj B = signedConj (A * B) := by
  ext i j
  simp only [signedConj, Matrix.of_apply, Matrix.mul_apply, star_sum, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    _ = (orderSign k * orderSign k) *
        (orderSign i * orderSign j * (star (B k j) * star (A i k))) := by ring
    _ = _ := by rw [sign_sq, one_mul]

private theorem preserves_inverse (D : HarmonicMatrix L) (hD : PreservesConjugation D)
    (hdet : IsUnit D.det) : PreservesConjugation D⁻¹ := by
  let R := Matrix.reindexRingEquiv ℂ (orderEquiv L)
  have hsym : R D = signedConj D := by
    ext i j
    exact hD i j
  have hleft : R D⁻¹ * signedConj D = 1 := by
    rw [← hsym, ← map_mul, D.nonsing_inv_mul hdet, map_one]
  have hright : signedConj D * signedConj D⁻¹ = 1 := by
    rw [signedConj_mul, D.mul_nonsing_inv hdet, signedConj_one]
  -- The two images of the inverse agree by cancellation against the common image of D.
  have hinv : R D⁻¹ = signedConj D⁻¹ := calc
    R D⁻¹ = R D⁻¹ * (signedConj D * signedConj D⁻¹) := by rw [hright, mul_one]
    _ = (R D⁻¹ * signedConj D) * signedConj D⁻¹ := (mul_assoc _ _ _).symm
    _ = signedConj D⁻¹ := by rw [hleft, one_mul]
  intro i j
  exact congrArg (fun A : HarmonicMatrix L => A i j) hinv

end OMA.P_mo_402809

open OMA.P_mo_402809 in
theorem OMA.solution : type_of% @OMA.S_mo_402809.main := by
  intro L D hD hpos
  have hprod : IsUnit (D * Dᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  rw [Matrix.det_mul] at hprod
  have hdet : IsUnit D.det := isUnit_of_mul_isUnit_left hprod
  refine ⟨D⁻¹, ?_, preserves_inverse D hD hdet⟩
  calc
    D⁻¹ * (D * Dᴴ) * (D⁻¹)ᴴ = (D⁻¹ * D) * (D⁻¹ * D)ᴴ := by
      simp only [Matrix.conjTranspose_mul, mul_assoc]
    _ = 1 := by rw [D.nonsing_inv_mul hdet, Matrix.conjTranspose_one, mul_one]
