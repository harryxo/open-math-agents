import OMAStatements.S_mo_231256
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_231256.main := by
  classical
  intro R _ _ _ _
  constructor
  · intro h
    by_cases hsingle : ({I : Ideal Rᵐᵒᵖ | I.IsMaximal} : Set (Ideal Rᵐᵒᵖ)).Subsingleton
    · exact hsingle.finite
    obtain ⟨I, hI, J, hJ, hne⟩ := not_subsingleton_iff.mp hsingle
    change I.IsMaximal at hI
    change J.IsMaximal at hJ
    have hone : (1 : Rᵐᵒᵖ) ∈ I ⊔ J := (I ⊔ J).eq_top_iff_one.mp (hI.coprime_of_ne hJ hne)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hone
    have ha0 : a ≠ 0 := by
      intro hz
      have hb1 : b = 1 := by simpa [hz] using hab
      exact (J.ne_top_iff_one.mp hJ.ne_top) (hb1 ▸ hb)
    have hb0 : b ≠ 0 := by
      intro hz
      have ha1 : a = 1 := by simpa [hz] using hab
      exact (I.ne_top_iff_one.mp hI.ne_top) (ha1 ▸ ha)
    have hfa := h a ha0 fun hu => hI.ne_top (I.eq_top_of_isUnit_mem ha hu)
    have hfb := h b hb0 fun hu => hJ.ne_top (J.eq_top_of_isUnit_mem hb hu)
    apply (hfa.union hfb).subset
    intro K hK
    change K.IsMaximal at hK
    by_cases haK : a ∈ K
    · right
      exact ⟨hK, fun hbK => (K.ne_top_iff_one.mp hK.ne_top) (hab ▸ K.add_mem haK hbK)⟩
    · exact Or.inl ⟨hK, haK⟩
  · intro h a _ _
    exact h.subset fun _ hI => hI.1
