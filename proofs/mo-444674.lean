import OMAStatements.S_mo_444674
import Mathlib

namespace OMA.P_mo_444674

open Matrix OMA.S_mo_444674
open scoped Matrix

private def toCoordinates : Matrix (Fin 2) (Fin 2) ℂ := !![2, -1; 1, 1]

private noncomputable def fromCoordinates : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 3, 1 / 3; -1 / 3, 2 / 3]

private theorem from_to : fromCoordinates * toCoordinates = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fromCoordinates, toCoordinates, Matrix.mul_apply, Fin.sum_univ_two]

private theorem to_from : toCoordinates * fromCoordinates = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fromCoordinates, toCoordinates, Matrix.mul_apply, Fin.sum_univ_two]

private theorem exponential (t : ℂ) :
    NormedSpace.exp (t • systemMatrix) =
      fromCoordinates * diagonal ![Complex.exp (-t), Complex.exp (2 * t)] * toCoordinates := by
  have hu : IsUnit fromCoordinates := ⟨⟨fromCoordinates, toCoordinates, from_to, to_from⟩, rfl⟩
  have hdiag : t • systemMatrix =
      fromCoordinates * diagonal ![-t, 2 * t] * fromCoordinates⁻¹ := by
    rw [Matrix.inv_eq_right_inv from_to]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [systemMatrix, fromCoordinates, toCoordinates, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecMul_diagonal] <;> ring
  have hv : NormedSpace.exp (![-t, 2 * t] : Fin 2 → ℂ) =
      ![Complex.exp (-t), Complex.exp (2 * t)] := by
    rw [Pi.exp_def]
    funext i
    rw [← Complex.exp_eq_exp_ℂ]
    fin_cases i <;> simp
  rw [hdiag, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, Matrix.inv_eq_right_inv from_to, hv]

private def first (z : Fin 2 → ℂ) : ℂ := 2 * z 0 - z 1

private def second (z : Fin 2 → ℂ) : ℂ := z 0 + z 1

private theorem flow_coordinates (t : ℂ) (z : Fin 2 → ℂ) :
    let w := NormedSpace.exp (t • systemMatrix) *ᵥ z
    first w = Complex.exp (-t) * first z ∧ second w = Complex.exp (2 * t) * second z := by
  dsimp only
  let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![Complex.exp (-t), Complex.exp (2 * t)]
  have h : toCoordinates *ᵥ (NormedSpace.exp (t • systemMatrix) *ᵥ z) =
      D *ᵥ (toCoordinates *ᵥ z) := by
    simp only [exponential, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, to_from, one_mul, D]
  constructor
  · have h0 := congrFun h 0
    rw [show (D *ᵥ (toCoordinates *ᵥ z)) 0 =
      Complex.exp (-t) * (toCoordinates *ᵥ z) 0 by simp [D, Matrix.mulVec_diagonal]] at h0
    simpa [first, toCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using h0
  · have h1 := congrFun h 1
    rw [show (D *ᵥ (toCoordinates *ᵥ z)) 1 =
      Complex.exp (2 * t) * (toCoordinates *ᵥ z) 1 by simp [D, Matrix.mulVec_diagonal]] at h1
    simpa [second, toCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

private theorem cubic_invariant (t : ℂ) (z : Fin 2 → ℂ) :
    cubic (NormedSpace.exp (t • systemMatrix) *ᵥ z) = cubic z := by
  obtain ⟨hx, hy⟩ := flow_coordinates t z
  change first _ ^ 2 * second _ = first z ^ 2 * second z
  rw [hx, hy]
  have he : Complex.exp (-t) ^ 2 * Complex.exp (2 * t) = 1 := by
    rw [← Complex.exp_nat_mul (-t) 2, ← Complex.exp_add]
    have harg : ((2 : ℕ) : ℂ) * (-t) + 2 * t = 0 := by norm_num
    rw [harg, Complex.exp_zero]
  calc
    (Complex.exp (-t) * first z) ^ 2 * (Complex.exp (2 * t) * second z) =
        (Complex.exp (-t) ^ 2 * Complex.exp (2 * t)) * (first z ^ 2 * second z) := by ring
    _ = _ := by rw [he, one_mul]

private theorem first_ne_zero (z : Fin 2 → ℂ) (hz : cubic z ≠ 0) : first z ≠ 0 := by
  intro hx
  apply hz
  change first z ^ 2 * second z = 0
  simp [hx]

theorem orbit_eq (z₀ : Fin 2 → ℂ) (h₀ : cubic z₀ ≠ 0) :
    Set.range (fun t : ℂ => NormedSpace.exp (t • systemMatrix) *ᵥ z₀) =
      {z | cubic z = cubic z₀} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact cubic_invariant t z₀
  · intro hz
    change cubic z = cubic z₀ at hz
    have hx₀ := first_ne_zero z₀ h₀
    have hx := first_ne_zero z (hz ▸ h₀)
    let t := -Complex.log (first z / first z₀)
    let w := NormedSpace.exp (t • systemMatrix) *ᵥ z₀
    have hfirst : first w = first z := by
      change first (NormedSpace.exp (t • systemMatrix) *ᵥ z₀) = first z
      rw [(flow_coordinates t z₀).1]
      simp [t, Complex.exp_log (div_ne_zero hx hx₀), hx₀]
    have hlevel : first w ^ 2 * second w = first z ^ 2 * second z :=
      (cubic_invariant t z₀).trans hz.symm
    rw [hfirst] at hlevel
    have hsecond := mul_left_cancel₀ (pow_ne_zero 2 hx) hlevel
    refine ⟨t, ?_⟩
    change w = z
    funext i
    unfold first at hfirst
    unfold second at hsecond
    fin_cases i
    · change w 0 = z 0
      linear_combination hfirst / 3 + hsecond / 3
    · change w 1 = z 1
      linear_combination -hfirst / 3 + 2 * hsecond / 3

end OMA.P_mo_444674

theorem OMA.solution : type_of% @OMA.S_mo_444674.main := by
  exact OMA.P_mo_444674.orbit_eq
