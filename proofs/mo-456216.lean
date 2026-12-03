import OMAStatements.S_mo_456216
import Mathlib

open OMA.S_mo_456216

theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  have diagonal (a : X → X) : iterateDist a a = 0 := by
    simp [iterateDist]
  have iterate_le (a b : X → X) (x : X) (n : ℕ) :
      edist ((a^[n]) x) ((b^[n]) x) ≤ iterateDist a b := by
    unfold iterateDist
    exact le_iSup_of_le x (le_iSup (fun k : ℕ => edist ((a^[k]) x) ((b^[k]) x)) n)
  refine ⟨diagonal f, ?_, ?_, ?_⟩
  · unfold iterateDist
    simp_rw [edist_comm ((f^[_]) _) ((g^[_]) _)]
  · apply iSup₂_le
    intro x n
    exact (edist_triangle _ ((g^[n]) x) _).trans
      (add_le_add (iterate_le f g x n) (iterate_le g h x n))
  · refine ⟨fun hz => ?_, fun e => e ▸ diagonal f⟩
    funext x
    have hx := iterate_le f g x 1
    rw [hz, Function.iterate_one, Function.iterate_one] at hx
    exact edist_eq_zero.mp (le_antisymm hx bot_le)
