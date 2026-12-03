import OMAStatements.S_mo_301754
import Mathlib

-- Credit: harryxo

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have hpos : 0 < 1 + a := by linarith
  constructor
  · intro h
    by_cases hw : 0 ≤ g + w
    · rw [max_eq_right hw] at h
      have hfg : 0 ≤ f + g := by linarith [mul_nonneg ha hw]
      rw [if_pos hfg]
      exact (eq_div_iff hpos.ne').2 (by nlinarith only [h])
    · have hw' := lt_of_not_ge hw
      rw [max_eq_left hw'.le, mul_zero, add_zero] at h
      have hfg : ¬ 0 ≤ f + g := by linarith
      rwa [if_neg hfg]
  · intro h
    by_cases hfg : 0 ≤ f + g
    · rw [if_pos hfg] at h
      have he := (eq_div_iff hpos.ne').1 h
      have hw : 0 ≤ g + w := by
        by_contra! hw
        nlinarith only [hfg, he, mul_neg_of_neg_of_pos hw hpos]
      rw [max_eq_right hw]
      nlinarith only [he]
    · rw [if_neg hfg] at h
      have hw : g + w ≤ 0 := by linarith [lt_of_not_ge hfg]
      simpa [max_eq_left hw] using h
