import OMAStatements.S_mo_212890
import Mathlib

open OMA.S_mo_212890

-- Credit: harryxo

theorem OMA.solution : type_of% @OMA.S_mo_212890.main := by
  ext p
  rcases p with ⟨x, y⟩
  simp only [triangle, p0, p1, p2, Set.mem_union, Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hx, hy, hxy⟩
    by_cases hx' : x ≤ 1 / 2
    · by_cases hy' : y ≤ 1 / 2
      · exact Or.inl (Or.inl ⟨2 * x, ⟨by linarith, by linarith⟩,
          2 * y, ⟨by linarith, by linarith⟩, by apply Prod.ext <;> dsimp <;> ring⟩)
      · exact Or.inr ⟨2 * x, ⟨by linarith, by linarith⟩,
          2 * (1 - x - y), ⟨by linarith, by linarith⟩, by apply Prod.ext <;> dsimp <;> ring⟩
    · exact Or.inl (Or.inr ⟨2 * (1 - x - y), ⟨by linarith, by linarith⟩,
        2 * y, ⟨by linarith, by linarith⟩, by apply Prod.ext <;> dsimp <;> ring⟩)
  · rintro ((h | h) | h)
    all_goals
      obtain ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, hp⟩ := h
      have hfirst := congrArg Prod.fst hp
      have hsecond := congrArg Prod.snd hp
      dsimp at hfirst hsecond
      exact ⟨by linarith, by linarith, by linarith⟩
