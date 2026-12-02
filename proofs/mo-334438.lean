import OMAStatements.S_mo_334438
import Mathlib

open CategoryTheory OMA.S_mo_334438

theorem OMA.solution : type_of% @OMA.S_mo_334438.main := by
  exact ⟨{ additiveCategoryStruct with
    id_comp := fun _ => rfl
    comp_id := fun _ => rfl
    assoc := fun _ _ _ => rfl }, rfl⟩
