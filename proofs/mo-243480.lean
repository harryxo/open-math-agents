import OMAStatements.S_mo_243480
import Mathlib

namespace OMA.P_mo_243480

open OMA.S_mo_243480

private theorem abs_update_ge (η : ℝ) (hη : 0 < η) (b : Bool) (x : ℝ)
    (hx : 1 ≤ |x|) : |x| ≤ |(1 + η) * x + (if b then η else -η)| := by
  rcases le_or_gt 0 x with hpos | hneg
  · rw [abs_of_nonneg hpos] at hx ⊢
    have hmul := mul_nonneg hη.le (sub_nonneg.mpr hx)
    refine le_trans ?_ (le_abs_self _)
    cases b <;> simp <;> nlinarith
  · rw [abs_of_neg hneg] at hx ⊢
    have hmul := mul_nonneg hη.le (sub_nonneg.mpr hx)
    refine le_trans ?_ (neg_le_abs _)
    cases b <;> simp <;> nlinarith

private theorem hit_threshold_iff (η : ℝ) (hη : 0 < η) (bs : List Bool) :
    hasHit (fun x => 1 ≤ |x|) η bs ↔ 1 ≤ |endpt η bs| := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [hasHit, ih]
    refine or_iff_left_of_imp (fun h => h.trans ?_)
    exact abs_update_ge η hη b _ h

private theorem past_boundary_ge (η : ℝ) (hη : 0 < η) (bs : List Bool)
    (h : hasHit (fun x => |x| = 1) η bs) : 1 ≤ |endpt η bs| := by
  induction bs with
  | nil => simp [hasHit] at h
  | cons b bs ih =>
    rcases h with h | h
    · exact h.ge
    · exact (ih h).trans (abs_update_ge η hη b _ (ih h))

private theorem first_hit_indicator (η : ℝ) (hη : 0 < η) (b : Bool) (bs : List Bool) :
    indicator (|endpt η (b :: bs)| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs) =
      indicator (|endpt η (b :: bs)| = 1) -
        indicator (|endpt η (b :: bs)| = 1 ∧ |endpt η bs| = 1) := by
  classical
  by_cases hnow : |endpt η (b :: bs)| = 1
  · have hprevious : hasHit (fun x => |x| = 1) η bs ↔ |endpt η bs| = 1 := by
      constructor
      · intro hpast
        have hge := past_boundary_ge η hη bs hpast
        have hup := abs_update_ge η hη b (endpt η bs) hge
        exact le_antisymm (hup.trans (le_of_eq hnow)) hge
      · intro hp
        cases bs with
        | nil => exact hp
        | cons c cs => exact Or.inl hp
    by_cases hprev : |endpt η bs| = 1 <;> simp [indicator, hnow, hprevious, hprev]
  · simp [indicator, hnow]

private theorem remain_average (η : ℝ) (hη : 0 < η) (bs : List Bool) :
    (indicator (|endpt η (true :: bs)| = 1 ∧ |endpt η bs| = 1) +
      indicator (|endpt η (false :: bs)| = 1 ∧ |endpt η bs| = 1)) / 2 =
      indicator (|endpt η bs| = 1) / 2 := by
  classical
  by_cases hprev : |endpt η bs| = 1
  · rcases le_or_gt 0 (endpt η bs) with hx | hx
    · have hval : endpt η bs = 1 := by simpa [abs_of_nonneg hx] using hprev
      have hstay : endpt η (false :: bs) = 1 := by
        simp [endpt, hval]
      have hleave : 1 < endpt η (true :: bs) := by
        simp [endpt, hval]
        linarith
      have hne : |endpt η (true :: bs)| ≠ 1 :=
        ne_of_gt (hleave.trans_le (le_abs_self _))
      simp [indicator, hprev, hstay, hne]
    · have hval : endpt η bs = -1 := by
        rw [abs_of_neg hx] at hprev
        linarith
      have hstay : endpt η (true :: bs) = -1 := by
        simp [endpt, hval]
      have hleave : 1 < -endpt η (false :: bs) := by
        simp [endpt, hval]
        linarith
      have hne : |endpt η (false :: bs)| ≠ 1 :=
        ne_of_gt (hleave.trans_le (neg_le_abs _))
      simp [indicator, hprev, hstay, hne]
  · simp [indicator, hprev]

private theorem avg_sub_half (n : ℕ) (f g : List Bool → ℝ) :
    avg n (fun bs => f bs - g bs / 2) = avg n f - avg n g / 2 := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    rw [← ih]
    congr 1
    funext bs
    ring

end OMA.P_mo_243480

open OMA.S_mo_243480 OMA.P_mo_243480

theorem OMA.solution : type_of% @OMA.S_mo_243480.main := by
  intro η hη n
  constructor
  · unfold boundary
    simp only [avg, List.tail_cons]
    rw [← avg_sub_half]
    congr 1
    funext bs
    rw [first_hit_indicator η hη, first_hit_indicator η hη]
    linarith [remain_average η hη bs]
  · exact congrArg (avg n) (funext fun bs => congrArg indicator
      (propext (hit_threshold_iff η hη bs)))
