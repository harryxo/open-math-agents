import OMAStatements.S_mo_482783
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_482783.main := by
  intro X
  constructor
  · rintro ⟨f, unit, mul⟩
    let b := f ∅
    have hb (x : X) : x = b := by
      by_contra hxb
      have hdisjoint : ({b} : Set X) ∩ {x} = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr (Ne.symm hxb))
      have hpair : f ({b, x} : Set X) = b := by
        have h := mul ({({b} : Set X), {x}} : Set (Set X))
        simpa only [Set.sInter_pair, hdisjoint, Set.image_pair, unit] using h.symm
      have hsubset : ({b, x} : Set X) ∩ {x} = {x} := Set.inter_eq_right.mpr (by simp)
      have h := mul ({({b, x} : Set X), {x}} : Set (Set X))
      exact hxb (by simpa only [Set.sInter_pair, hsubset, Set.image_pair, unit, hpair] using h)
    exact ⟨⟨b⟩, ⟨fun x y => (hb x).trans (hb y).symm⟩⟩
  · rintro ⟨⟨b⟩, h⟩
    exact ⟨fun _ => b, fun x => h.elim b x, fun _ => rfl⟩
