import OMAStatements.S_mo_364714
import Mathlib

namespace OMA.P_mo_364714

open OMA.S_mo_364714
open scoped Matrix

private theorem exists_unit_direction (e : Fin 3 → Vec)
    (he : ∀ i, dotProduct (e i) (e i) = 1) :
    ∃ u : Vec, dotProduct u u = 1 ∧ ∀ i, dotProduct (e i) u ≠ 0 := by
  let f : Fin 3 → Module.Dual ℝ Vec := fun i => dotProductBilin ℝ ℝ (e i)
  obtain ⟨w, hw⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f (fun i => by
    refine ⟨e i, ?_⟩
    change dotProduct (e i) (e i) ≠ 0
    rw [he]
    exact one_ne_zero)
  change ∀ i, dotProduct (e i) w ≠ 0 at hw
  have hw0 : w ≠ 0 := by
    intro h
    exact hw 0 (by simp [h])
  have hnn : 0 ≤ dotProduct w w := Finset.sum_nonneg (fun j _ => mul_self_nonneg (w j))
  have hpos : 0 < dotProduct w w :=
    lt_of_le_of_ne hnn (Ne.symm (mt dotProduct_self_eq_zero.mp hw0))
  let r := Real.sqrt (dotProduct w w)
  have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hrsq : r ^ 2 = dotProduct w w := Real.sq_sqrt hnn
  refine ⟨r⁻¹ • w, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrsq]
    field_simp
  · intro i
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hr) (hw i)

theorem multiple_solutions (e : Fin 3 → Vec)
    (he : ∀ i, dotProduct (e i) (e i) = 1) :
    ∃ (q : Fin 3 → Vec) (x y : ℝ × Vec × Vec),
      x ≠ y ∧ IsSolution e q x ∧ IsSolution e q y := by
  obtain ⟨u, hu, hdot⟩ := exists_unit_direction e he
  let q : Fin 3 → Vec := fun i => (dotProduct (e i) u)⁻¹ • (e i ⨯₃ u)
  have hscaled (i : Fin 3) : dotProduct (e i) u • q i = e i ⨯₃ u := by
    dsimp only [q]
    rw [smul_smul, mul_inv_cancel₀ (hdot i), one_smul]
  refine ⟨q, (1, u, 0), (1, -u, 0), ?_, ?_, ?_⟩
  · intro h
    have hsame := congrArg (fun x : ℝ × Vec × Vec => dotProduct (e 0) x.2.1) h
    change dotProduct (e 0) u = dotProduct (e 0) (-u) at hsame
    rw [dotProduct_neg] at hsame
    exact hdot 0 (by linarith)
  · refine ⟨by simp, hu, fun i => ⟨hdot i, ?_⟩⟩
    simp [hscaled]
  · refine ⟨by simp, by simpa only [neg_dotProduct_neg] using hu,
      fun i => ⟨by simpa using hdot i, ?_⟩⟩
    simp only [one_smul, dotProduct_zero, zero_smul, sub_zero, smul_zero, add_zero,
      dotProduct_neg, map_neg, neg_smul, hscaled, sub_self]

end OMA.P_mo_364714

theorem OMA.solution : type_of% @OMA.S_mo_364714.main := by
  exact OMA.P_mo_364714.multiple_solutions
