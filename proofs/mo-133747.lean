import OMAStatements.S_mo_133747
import Mathlib

open OMA.S_mo_133747

namespace OMA.P_mo_133747

private def slot {n : ℕ} (region : Cell n → Fin n) (j : Fin 4) (e : Entry n) : Cell n :=
  if j = 0 then e.1
  else if j = 1 then (e.1.1, e.2)
  else if j = 2 then (e.1.2, e.2)
  else (region e.1, e.2)

end OMA.P_mo_133747

open OMA.P_mo_133747

theorem OMA.solution : type_of% @OMA.S_mo_133747.main := by
  intro n _ region allowed
  let M (j : Fin 4) : Matroid (Entry n) :=
    (Matroid.freeOn (Set.univ : Set (Cell n))).comapOn allowed (slot region j)
  have hI (j : Fin 4) (I : Set (Entry n)) :
      (M j).Indep I ↔ Set.InjOn (slot region j) I ∧ I ⊆ allowed := by
    simp [M, Matroid.comapOn_indep_iff]
  refine ⟨M, fun j => by simp [M], fun I => ?_⟩
  constructor
  · rintro ⟨hCover, hIndep⟩
    choose entry hEntry hCell using fun c : Cell n => hCover (Set.mem_univ c)
    let g (c : Cell n) : Fin n := (entry c).2
    have hg (c : Cell n) : (c, g c) ∈ I := by
      have he : (c, g c) = entry c := Prod.ext (hCell c).symm rfl
      rw [he]
      exact hEntry c
    have hInj (j : Fin 4) := ((hI j I).1 (hIndep j)).1
    have hAllowed := ((hI 0 I).1 (hIndep 0)).2
    have hComplete : IsCompletion region allowed g := by
      refine ⟨fun c => hAllowed (hg c), ?_, ?_, ?_⟩
      · intro c d h
        exact congrArg Prod.fst (hInj 1 (hg c) (hg d) h)
      · intro c d h
        exact congrArg Prod.fst (hInj 2 (hg c) (hg d) h)
      · intro c d h
        exact congrArg Prod.fst (hInj 3 (hg c) (hg d) h)
    refine ⟨g, hComplete, Set.Subset.antisymm ?_ ?_⟩
    · intro e he
      exact ⟨e.1, hInj 0 (hg e.1) he rfl⟩
    · rintro _ ⟨c, rfl⟩
      exact hg c
  · rintro ⟨g, ⟨hg, hRow, hCol, hReg⟩, rfl⟩
    refine ⟨fun c _ => ⟨(c, g c), ⟨c, rfl⟩, rfl⟩, fun j => (hI j _).2 ⟨?_, ?_⟩⟩
    · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ h
      have hcd : c = d := by
        fin_cases j
        · exact h
        · exact hRow h
        · exact hCol h
        · exact hReg h
      subst d
      rfl
    · rintro _ ⟨c, rfl⟩
      exact hg c
