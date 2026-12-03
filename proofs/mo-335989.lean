import OMAStatements.S_mo_335989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335989.main := by
  intro L K blocks hb x hx
  have allRows :
      (Finset.univ.filter (fun i : Fin L => ∑ j ∈ blocks i, x j ≠ 0)) = Finset.univ := by
    refine Finset.filter_eq_self.mpr ?_
    intro i _
    have hsum : (∑ j ∈ blocks i, (0 : ℝ)) < ∑ j ∈ blocks i, x j :=
      Finset.sum_lt_sum_of_nonempty (hb i) (fun j _ => hx j)
    exact ne_of_gt (by simpa using hsum)
  rw [allRows, Finset.card_univ, Fintype.card_fin]
