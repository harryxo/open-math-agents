import OMAStatements.S_mo_207930
import Mathlib

namespace OMA.P_mo_207930

def posUnits : Subgroup ℚˣ where
  carrier := {u | 0 < (u : ℚ)}
  mul_mem' := by
    intro a b ha hb
    have ha' : (0 : ℚ) < (a : ℚ) := ha
    have hb' : (0 : ℚ) < (b : ℚ) := hb
    show (0 : ℚ) < ((a * b : ℚˣ) : ℚ)
    rw [Units.val_mul]
    exact mul_pos ha' hb'
  one_mem' := by
    show (0 : ℚ) < ((1 : ℚˣ) : ℚ)
    simp
  inv_mem' := by
    intro a ha
    have ha' : (0 : ℚ) < (a : ℚ) := ha
    show (0 : ℚ) < ((a⁻¹ : ℚˣ) : ℚ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr ha'

end OMA.P_mo_207930

open OMA.P_mo_207930 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207930.main) := by
  intro h
  have hle : Subgroup.closure
      {u : ℚˣ | ∃ p : ℕ, p.Prime ∧ u = OMA.S_mo_207930.shifted p} ≤ posUnits := by
    rw [Subgroup.closure_le]
    rintro u ⟨p, -, rfl⟩
    show (0 : ℚ) < ((OMA.S_mo_207930.shifted p : ℚˣ) : ℚ)
    simp only [OMA.S_mo_207930.shifted, Units.val_mk0]
    positivity
  have hm : (-1 : ℚˣ) ∈ posUnits := hle (h ▸ Subgroup.mem_top _)
  have h0 : (0 : ℚ) < ((-1 : ℚˣ) : ℚ) := hm
  norm_num at h0
