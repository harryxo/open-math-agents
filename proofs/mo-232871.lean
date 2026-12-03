import OMAStatements.S_mo_232871
import Mathlib

open OMA.S_mo_232871 in
theorem OMA.solution : type_of% @OMA.S_mo_232871.main := by
  intro G _ u hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨z, w⟩
    apply Prod.ext
    · change (x + z) + (x + z) - (y + w) = (x + x - y) + (z + z - w)
      abel
    · rfl
  · intro x
    change (x + x - x, x) = (x, x)
    simp
  · intro f hf
    have hzero : (0 : G) = f 0 := by
      simpa [shear] using congrArg Prod.fst (congrFun hf (0, 0))
    have hneg : -u = f 0 := by
      simpa [shear] using congrArg Prod.fst (congrFun hf (0, u))
    have huzero := neg_eq_zero.mp (hneg.trans hzero.symm)
    exact hu (by simp [huzero])
  · intro f hf
    have hzero : (0 : G) = f 0 := by
      simpa [shear] using congrArg Prod.fst (congrFun hf (0, 0))
    have hdouble : u + u = f 0 := by
      simpa [shear] using congrArg Prod.fst (congrFun hf (u, 0))
    exact hu (hdouble.trans hzero.symm)
