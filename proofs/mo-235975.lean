import OMAStatements.S_mo_235975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235975.main := by
  intro a b
  refine ⟨?_, fun ha => mul_div_cancel₀ b ha⟩
  constructor
  · rintro ⟨ha, hb, hab⟩
    refine ⟨ha, div_ne_zero hb ha, ?_⟩
    intro h
    exact hab ((div_eq_one_iff_eq ha).mp h).symm
  · rintro ⟨ha, hb, hr⟩
    refine ⟨ha, ?_, ?_⟩
    · intro h
      exact hb (by rw [h, zero_div])
    · intro h
      exact hr ((div_eq_one_iff_eq ha).mpr h.symm)
