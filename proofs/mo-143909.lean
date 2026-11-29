import OMAStatements.S_mo_143909
import Mathlib

namespace OMA.P_mo_143909

theorem comm_of_prop {G : Type*} [Group G]
    (hP : ∀ a b : G, ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m) (a b : G) :
    a * b = b * a := by
  obtain ⟨c, n, m, rfl, rfl⟩ := hP a b
  exact zpow_mul_comm c n m

theorem finset_in_zpowers {G : Type*} [Group G]
    (hP : ∀ a b : G, ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m) (S : Finset G) :
    ∃ c : G, ∀ s ∈ S, s ∈ Subgroup.zpowers c := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert x S _ ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, n, m, hx, hcd⟩ := hP x c
    have hcmem : c ∈ Subgroup.zpowers d := ⟨m, hcd.symm⟩
    refine ⟨d, ?_⟩
    intro s hs
    rcases Finset.mem_insert.mp hs with h | h
    · subst h
      exact ⟨n, hx.symm⟩
    · exact (Subgroup.zpowers_le.mpr hcmem) (hc s h)

theorem fg_cyclic_of_prop {G : Type*} [Group G]
    (hP : ∀ a b : G, ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m)
    (H : Subgroup G) (hH : H.FG) : IsCyclic H := by
  obtain ⟨S, hS⟩ := hH
  obtain ⟨c, hc⟩ := finset_in_zpowers hP S
  have hle : H ≤ Subgroup.zpowers c := by
    rw [← hS, Subgroup.closure_le]
    intro s hs
    exact hc s hs
  exact Subgroup.isCyclic_of_le hle

theorem prop_of_fg_cyclic {G : Type*} [Group G]
    (hC : ∀ H : Subgroup G, H.FG → IsCyclic H) (a b : G) :
    ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m := by
  classical
  let H : Subgroup G := Subgroup.closure ((({a, b} : Finset G)) : Set G)
  have hfg : H.FG := ⟨{a, b}, rfl⟩
  have hcyc : IsCyclic H := hC H hfg
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have ha : a ∈ H := Subgroup.subset_closure (by simp)
  have hb : b ∈ H := Subgroup.subset_closure (by simp)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨a, ha⟩)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨b, hb⟩)
  refine ⟨(g : G), n, m, ?_, ?_⟩
  · have := congrArg Subtype.val hn
    simpa using this.symm
  · have := congrArg Subtype.val hm
    simpa using this.symm

end OMA.P_mo_143909

theorem OMA.solution : type_of% @OMA.S_mo_143909.main := by
  intro G _
  refine ⟨fun hP => OMA.P_mo_143909.comm_of_prop hP, ?_, ?_⟩
  · intro hP H hH
    exact OMA.P_mo_143909.fg_cyclic_of_prop hP H hH
  · intro hC a b
    exact OMA.P_mo_143909.prop_of_fg_cyclic hC a b
