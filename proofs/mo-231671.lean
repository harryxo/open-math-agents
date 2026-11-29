import OMAStatements.S_mo_231671
import Mathlib

open OMA.S_mo_231671

theorem OMA.solution : type_of% @OMA.S_mo_231671.main := by
  intro n points k hunique tour hlocal
  obtain ⟨best, hbest, hmin⟩ :=
    Finset.exists_min_image (tours n) (tourLength points) ⟨tour, hlocal.1⟩
  have hbestLocal : locallyOptimal points k best :=
    ⟨hbest, fun other hother _ => hmin other hother⟩
  have hsame := hunique.unique hlocal hbestLocal
  simpa only [hsame] using hmin
