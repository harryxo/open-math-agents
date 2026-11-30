import OMAStatements.S_mo_38360
import Mathlib

namespace OMA.P_mo_38360

open Matrix OMA.S_mo_38360

private theorem tensor_mul (d : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    tensorPower d A * tensorPower d B = tensorPower d (A * B) := by
  ext x y
  simp only [tensorPower, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

private theorem tensor_one (d : ℕ) : tensorPower d 1 = 1 := by
  classical
  ext x y
  simp only [tensorPower, Matrix.one_apply, Fintype.prod_ite_zero, Finset.prod_const_one, funext_iff]

private theorem base_inverse (k : Fin 3) :
    base k * inverse k = 1 ∧ inverse k * base k = 1 := by
  constructor <;> ext i j <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [base, inverse, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem counts_injective (d : ℕ) :
    Function.Injective (rationalCounts (d := d)) := by
  intro v w h
  funext i
  have hi : (v i : ℚ) = (w i : ℚ) := congrFun h i
  exact_mod_cast hi

end OMA.P_mo_38360

open Matrix OMA.S_mo_38360 OMA.P_mo_38360

theorem OMA.solution : type_of% @OMA.S_mo_38360.main := by
  intro d n k y
  classical
  let D := tensorPower d (base k)
  let E := tensorPower d (inverse k)
  let z := E *ᵥ y
  have hDE : D * E = 1 := by
    dsimp only [D, E]
    rw [tensor_mul, (base_inverse k).1, tensor_one]
  have hED : E * D = 1 := by
    dsimp only [E, D]
    rw [tensor_mul, (base_inverse k).2, tensor_one]
  have hfiber (v : Word d → ℕ) :
      D *ᵥ rationalCounts v = y ↔ rationalCounts v = z := by
    constructor
    · intro h
      have hc := congrArg (fun w => E *ᵥ w) h
      simpa only [Matrix.mulVec_mulVec, hED, Matrix.one_mulVec, z] using hc
    · intro h
      have hc := congrArg (fun w => D *ᵥ w) h
      simpa only [z, Matrix.mulVec_mulVec, hDE, Matrix.one_mulVec] using hc
  unfold transformedMass originalMass
  change (∑ v ∈ histograms d n, if D *ᵥ rationalCounts v = y then weight n v else 0) =
    if h : ∃ v ∈ histograms d n, rationalCounts v = z then weight n h.choose else 0
  simp only [hfiber]
  by_cases h : ∃ v ∈ histograms d n, rationalCounts v = z
  · rw [dif_pos h]
    calc
      _ = (if rationalCounts h.choose = z then weight n h.choose else 0) := by
        refine Finset.sum_eq_single h.choose (fun v hv hne => ?_) ?_
        · have hn : rationalCounts v ≠ z :=
            fun hz => hne (counts_injective d (hz.trans h.choose_spec.2.symm))
          exact if_neg hn
        · exact fun hn => (hn h.choose_spec.1).elim
      _ = _ := if_pos h.choose_spec.2
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun v hv => ?_
    exact if_neg (fun hz => h ⟨v, hv, hz⟩)
