import OMAStatements.S_mo_110960
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_110960.main := by
  intro F G δ h a b c d
  obtain ⟨hbdLower, hbdUpper⟩ := abs_le.mp (h b d)
  obtain ⟨hadLower, hadUpper⟩ := abs_le.mp (h a d)
  obtain ⟨hbcLower, hbcUpper⟩ := abs_le.mp (h b c)
  obtain ⟨hacLower, hacUpper⟩ := abs_le.mp (h a c)
  exact abs_le.mpr ⟨by linarith only [hbdLower, hadUpper, hbcUpper, hacLower],
    by linarith only [hbdUpper, hadLower, hbcLower, hacUpper]⟩
