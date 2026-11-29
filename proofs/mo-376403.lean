import OMAStatements.S_mo_376403
import Mathlib

namespace OMA.P_mo_376403

/-- Running maxima of a sequence, starting from zero. -/
noncomputable def runMax (s : ℕ → Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => 0
  | n + 1 => max (runMax s n) (s n)

theorem runMax_mono (s : ℕ → Ordinal.{0}) : Monotone (runMax s) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_max_left _ _

theorem le_runMax (s : ℕ → Ordinal.{0}) (n : ℕ) : s n ≤ runMax s (n + 1) :=
  le_max_right _ _

theorem runMax_lt (s : ℕ → Ordinal.{0}) (α : Ordinal.{0}) (h0 : 0 < α)
    (hs : ∀ n, s n < α) : ∀ n, runMax s n < α := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => exact max_lt ih (hs n)

end OMA.P_mo_376403

open OMA.P_mo_376403 in
theorem OMA.solution : type_of% @OMA.S_mo_376403.main := by
  intro α hα hcard
  have h0 : 0 < α := by
    rcases eq_or_ne α 0 with h | h
    · exact absurd (h ▸ hα) Order.not_isSuccLimit_bot
    · exact pos_iff_ne_zero.mpr h
  have hcount : (Set.Iio α).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal,
      Cardinal.lift_le_aleph0]
    exact hcard
  obtain ⟨s, hs⟩ := hcount.exists_eq_range ⟨0, h0⟩
  have hsα : ∀ n, s n < α := by
    intro n
    have : s n ∈ Set.Iio α := by rw [hs]; exact ⟨n, rfl⟩
    exact this
  set a := runMax s with ha
  have haα : ∀ n, a n < α := runMax_lt s α h0 hsα
  have hcof : ∀ δ < α, ∃ m, δ ≤ a m := by
    intro δ hδ
    have : δ ∈ Set.range s := by rw [← hs]; exact hδ
    obtain ⟨n, rfl⟩ := this
    exact ⟨n + 1, le_runMax s n⟩
  classical
  let f : Ordinal.{0} → Ordinal.{0} := fun β =>
    if h : ∃ m, β ≤ a m then a (Nat.find h - 1) else 0
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro β _
    simp only [f]
    split_ifs
    · exact haα _
    · exact h0
  · intro β hβ0 hβα
    have h : ∃ m, β ≤ a m := hcof β hβα
    simp only [f, dif_pos h]
    have hne : Nat.find h ≠ 0 := by
      intro hz
      have := Nat.find_spec h
      rw [hz] at this
      have : β ≤ 0 := this
      exact absurd hβ0 (not_lt.mpr this)
    have := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
    exact not_le.mp this
  · intro β γ hβγ hγα
    have hγ : ∃ m, γ ≤ a m := hcof γ hγα
    have hβ : ∃ m, β ≤ a m := by
      obtain ⟨m, hm⟩ := hγ
      exact ⟨m, hβγ.trans hm⟩
    simp only [f, dif_pos hβ, dif_pos hγ]
    apply runMax_mono s
    have : Nat.find hβ ≤ Nat.find hγ := Nat.find_min' hβ (hβγ.trans (Nat.find_spec hγ))
    omega
  · intro δ hδ
    obtain ⟨m, hm⟩ := hcof δ hδ
    refine ⟨Order.succ (a m), hα.succ_lt (haα m), ?_⟩
    have h : ∃ k, Order.succ (a m) ≤ a k := hcof _ (hα.succ_lt (haα m))
    simp only [f, dif_pos h]
    have hgt : m < Nat.find h := by
      by_contra hle
      have h1 := Nat.find_spec h
      have h2 : a (Nat.find h) ≤ a m := runMax_mono s (not_lt.mp hle)
      exact absurd (h1.trans h2) (not_le.mpr (Order.lt_succ (a m)))
    exact hm.trans (runMax_mono s (by omega))
