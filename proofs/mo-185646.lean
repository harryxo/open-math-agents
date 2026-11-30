import OMAStatements.S_mo_185646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_185646.main := by
  classical
  intro K _ d n f s t
  constructor
  · rintro ⟨hne, himage⟩
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by
      by_contra h
      exact hne (funext fun i => not_not.mp (not_exists.mp h i))
    let u : Fin d → K := fun j => if j = i then (s i - t i)⁻¹ else 0
    refine ⟨u, himage, ?_⟩
    rw [Finset.sum_eq_single i]
    · simpa only [u, if_pos rfl] using inv_mul_cancel₀ (sub_ne_zero.mpr hi)
    · intro j _ hj
      simp [u, hj]
    · simp
  · rintro ⟨u, himage, hsum⟩
    refine ⟨?_, himage⟩
    intro heq
    subst t
    simpa using hsum
