import OMAStatements.S_mo_334560
import Mathlib

open OMA.S_mo_334560

namespace OMA.P_mo_334560

private theorem priority_cross {x y : Room} (h : priority y ≤ priority x) :
    y.p * x.c ≤ x.p * y.c := by
  have hx := add_nonneg x.p_nonneg x.c_nonneg
  have hy := add_nonneg y.p_nonneg y.c_nonneg
  rcases eq_or_lt_of_le hx with hx0 | hx0
  · have hp : x.p = 0 := by linarith [x.c_nonneg, x.p_nonneg]
    have hc : x.c = 0 := by linarith
    simp [hp, hc]
  rcases eq_or_lt_of_le hy with hy0 | hy0
  · have hp : y.p = 0 := by linarith [y.c_nonneg, y.p_nonneg]
    have hc : y.c = 0 := by linarith
    simp [hp, hc]
  have hc := (div_le_div_iff₀ hy0 hx0).mp h
  nlinarith only [hc]

private theorem utility_cons_mono (x : Room) {a b : List Room} (h : utility a ≤ utility b) :
    utility (x :: a) ≤ utility (x :: b) := by
  have hm := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr x.p_le_one)
  simp only [utility]
  linarith only [hm]

private theorem swap_le {x y : Room} (h : priority y ≤ priority x) (rest : List Room) :
    utility (y :: x :: rest) ≤ utility (x :: y :: rest) := by
  have hc := priority_cross h
  simp only [utility]
  nlinarith only [hc]

private theorem move_to_front (x : Room) (before after : List Room)
    (h : ∀ y ∈ before, priority y ≤ priority x) :
    utility (before ++ x :: after) ≤ utility (x :: (before ++ after)) := by
  induction before with
  | nil => simp
  | cons y ys ih =>
    have hy := h y (by simp)
    have hys := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simpa only [List.cons_append] using
      (utility_cons_mono y hys).trans (swap_le hy (ys ++ after))

private theorem utility_le_sorted {plan sorted : List Room} (hperm : plan.Perm sorted)
    (hsorted : sorted.Pairwise (fun x y => priority y ≤ priority x)) :
    utility plan ≤ utility sorted := by
  induction sorted generalizing plan with
  | nil => rw [hperm.eq_nil]
  | cons x xs ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hsorted
    obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp
      (hperm.mem_iff.mpr (by simp : x ∈ x :: xs))
    have hp : (before ++ after).Perm xs := (List.perm_middle.symm.trans hperm).cons_inv
    have hbefore : ∀ y ∈ before, priority y ≤ priority x := by
      intro y hy
      have hymem : y ∈ x :: xs := hperm.mem_iff.mp (List.mem_append.mpr (Or.inl hy))
      rcases List.mem_cons.mp hymem with rfl | hymem
      · exact le_rfl
      · exact hfirst y hymem
    exact (move_to_front x before after hbefore).trans (utility_cons_mono x (ih hp htail))

private theorem ordered_pairwise (rooms : List Room) :
    (ordered rooms).Pairwise (fun x y => priority y ≤ priority x) := by
  have ht : ∀ x y z : Room, decide (priority y ≤ priority x) →
      decide (priority z ≤ priority y) → decide (priority z ≤ priority x) := by
    intro x y z
    simp only [decide_eq_true_eq]
    exact fun hxy hyz => hyz.trans hxy
  have htotal : ∀ x y : Room, decide (priority y ≤ priority x) ||
      decide (priority x ≤ priority y) := by
    intro x y
    simpa only [Bool.or_eq_true_iff, decide_eq_true_eq] using le_total (priority y) (priority x)
  simpa only [ordered, decide_eq_true_eq] using List.pairwise_mergeSort ht htotal rooms

private theorem best_spec (rooms : List Room) (n : ℕ) :
    (∃ plan : List Room, plan.Sublist rooms ∧ plan.length ≤ n ∧ utility plan = best rooms n) ∧
    (∀ other : List Room, other.Sublist rooms → other.length ≤ n → utility other ≤ best rooms n) := by
  induction rooms generalizing n with
  | nil =>
    refine ⟨⟨[], List.nil_sublist _, Nat.zero_le _, by simp [utility, best]⟩, ?_⟩
    intro other hsub _
    simp [List.sublist_nil.mp hsub, utility, best]
  | cons x xs ih =>
    cases n with
    | zero =>
      refine ⟨⟨[], List.nil_sublist _, le_rfl, rfl⟩, ?_⟩
      intro other _ hlen
      have hz : other = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
      simp [hz, utility, best]
    | succ k =>
      obtain ⟨⟨take, htSub, htLen, htVal⟩, htOpt⟩ := ih k
      obtain ⟨⟨skip, hsSub, hsLen, hsVal⟩, hsOpt⟩ := ih (k + 1)
      let searchValue := x.p - x.c + (1 - x.p) * best xs k
      have htake : utility (x :: take) = searchValue := by simp [utility, htVal, searchValue]
      have hbest : best (x :: xs) (k + 1) = max (best xs (k + 1)) searchValue := rfl
      constructor
      · by_cases h : best xs (k + 1) ≤ searchValue
        · exact ⟨x :: take, htSub.cons_cons x, Nat.succ_le_succ htLen,
            htake.trans (hbest.trans (max_eq_right h)).symm⟩
        · exact ⟨skip, hsSub.cons x, hsLen,
            hsVal.trans (hbest.trans (max_eq_left (le_of_not_ge h))).symm⟩
      · intro other hsub hlen
        rw [hbest]
        rcases List.sublist_cons_iff.mp hsub with hskip | ⟨rest, rfl, hrest⟩
        · exact (hsOpt other hskip hlen).trans (le_max_left _ _)
        · have hlen' : rest.length ≤ k := Nat.le_of_succ_le_succ hlen
          have hm := mul_le_mul_of_nonneg_left (htOpt rest hrest hlen')
            (sub_nonneg.mpr x.p_le_one)
          have hsearch : utility (x :: rest) ≤ searchValue := by
            simp only [utility, searchValue]
            linarith only [hm]
          exact hsearch.trans (le_max_right _ _)

end OMA.P_mo_334560

open OMA.P_mo_334560

theorem OMA.solution : type_of% @OMA.S_mo_334560.main := by
  intro rooms n
  have hperm : (ordered rooms).Perm rooms := List.mergeSort_perm _ _
  obtain ⟨⟨plan, hsub, hlen, hval⟩, hopt⟩ := best_spec (ordered rooms) n
  refine ⟨plan, hsub.subperm.trans hperm.subperm, hlen, hval, ?_⟩
  intro other hlegal hlen'
  obtain ⟨sorted, horder, hs⟩ := hlegal.trans hperm.symm.subperm
  have hsorted := List.Pairwise.sublist hs (ordered_pairwise rooms)
  have hsize : sorted.length ≤ n := horder.length_eq ▸ hlen'
  rw [hval]
  exact (utility_le_sorted horder.symm hsorted).trans (hopt sorted hs hsize)
