import OMAStatements.S_mo_362060
import Mathlib

open Polynomial

namespace OMA.P_mo_362060

open OMA.S_mo_362060

private theorem factors_monic (m : ℕ) (v : Fin m → ℂ) :
    (factors m v).Monic := by
  unfold factors
  exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (v i)

private theorem factors_degree (m : ℕ) (v : Fin m → ℂ) :
    (factors m v).natDegree = m := by
  unfold factors
  rw [natDegree_prod_of_monic]
  · simp
  · intro i _
    exact monic_X_sub_C (v i)

private theorem coeff_criticalPart (n m : ℕ) (v : Fin m → ℂ) (k : ℕ) :
    (criticalPart n m v).coeff k =
      ((n - m : ℕ) : ℂ) * (factors m v).coeff k + (factors m v).coeff k * (k : ℂ) := by
  unfold criticalPart
  rw [coeff_add, coeff_C_mul]
  cases k with
  | zero => simp
  | succ k => simp only [coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]

private theorem criticalPart_data (n m : ℕ) (v : Fin m → ℂ) (hmn : m < n) :
    (criticalPart n m v).natDegree = m ∧ criticalPart n m v ≠ 0 := by
  have htop : (factors m v).coeff m = 1 := by
    simpa only [factors_degree m v] using (factors_monic m v).coeff_natDegree
  have hcast : ((n - m : ℕ) : ℂ) + (m : ℂ) = (n : ℂ) := by
    exact_mod_cast Nat.sub_add_cancel hmn.le
  have hcoeff : (criticalPart n m v).coeff m ≠ 0 := by
    rw [coeff_criticalPart, htop, mul_one, one_mul, hcast]
    exact Nat.cast_ne_zero.mpr (by omega)
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ hcoeff, ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have hzero : (factors m v).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rwa [factors_degree])
    simp [coeff_criticalPart, hzero]
  · intro h
    exact hcoeff (by simp [h])

private theorem derivative_shifted (n m : ℕ) (v : Fin m → ℂ) (hmn : m < n) (z : ℂ) :
    (shiftedPoly n m v z).derivative = X ^ (n - m - 1) * criticalPart n m v := by
  unfold shiftedPoly basePoly criticalPart
  rw [derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_X_pow]
  have hpow : (X : Polynomial ℂ) ^ (n - m) = X ^ (n - m - 1) * X := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hpow]
  ring

private theorem derivative_root (n m : ℕ) (v : Fin m → ℂ) (hmn : m < n)
    (z w : ℂ) (hz : z ≠ 0) (hw : (shiftedPoly n m v z).IsRoot w) :
    (shiftedPoly n m v z).derivative.IsRoot w ↔ (criticalPart n m v).IsRoot w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    have hpos : n - m ≠ 0 := by omega
    have hzn : z ^ n ≠ 0 := pow_ne_zero _ hz
    simp [IsRoot, shiftedPoly, basePoly, zero_pow hpos, hzn] at hw
  simp [IsRoot, derivative_shifted n m v hmn z, pow_ne_zero (n - m - 1) hw0]

private theorem criticalValues_zero (n m : ℕ) (v : Fin m → ℂ)
    (hpart : criticalPart n m v ≠ 0) (z : ℂ) :
    (criticalValues n m v).eval (z ^ n) = 0 ↔
      ∃ w, (shiftedPoly n m v z).IsRoot w ∧ (criticalPart n m v).IsRoot w := by
  rw [criticalValues, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map]
  simp only [Multiset.mem_map, Function.comp_apply, eval_sub, eval_X, eval_C,
    sub_eq_zero, mem_roots hpart, IsRoot, shiftedPoly]
  constructor
  · rintro ⟨w, hpart, hw⟩
    exact ⟨w, hw.symm, hpart⟩
  · rintro ⟨w, hw, hpart⟩
    exact ⟨w, hpart, hw.symm⟩

end OMA.P_mo_362060

open OMA.S_mo_362060 OMA.P_mo_362060

theorem OMA.solution : type_of% @OMA.S_mo_362060.main := by
  intro n m v _ hmn
  obtain ⟨hdegree, hpart⟩ := criticalPart_data n m v hmn
  have hsplit : (criticalPart n m v).Splits := IsAlgClosed.splits _
  have hvalues : criticalValues n m v =
      (((criticalPart n m v).roots.map (basePoly n m v).eval).map
        fun a => X - C a).prod := by
    simp only [criticalValues, Multiset.map_map, Function.comp_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [hvalues]
    exact monic_multisetProd_X_sub_C _
  · rw [hvalues, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
      ← hsplit.natDegree_eq_card_roots, hdegree]
  · intro z hz
    constructor
    · intro h hzval
      obtain ⟨w, hw, hwpart⟩ := (criticalValues_zero n m v hpart z).mp hzval
      exact h w hw ((derivative_root n m v hmn z w hz hw).mpr hwpart)
    · intro h w hw hwderiv
      exact h ((criticalValues_zero n m v hpart z).mpr
        ⟨w, hw, (derivative_root n m v hmn z w hz hw).mp hwderiv⟩)
