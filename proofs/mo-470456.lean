import OMAStatements.S_mo_470456
import Mathlib

namespace OMA.P_mo_470456

open SimpleGraph OMA.S_mo_470456

variable {V : Type} {G H : SimpleGraph V} {k : ℕ}

private abbrev IncreasingPair (c : V → Fin k) :=
  {x : V × V // c x.1 < c x.2}

private abbrev Palette (c : V → Fin k) :=
  Fin k ⊕ IncreasingPair c

private def increasingPair (c : V → Fin k) (x : V × V) (h : c x.1 ≠ c x.2) :
    IncreasingPair c :=
  if hlt : c x.1 < c x.2 then ⟨x, hlt⟩
  else ⟨x.swap, lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩

private def pairColor (c : V → Fin k) (x : V × V) : Palette c :=
  if h : c x.1 = c x.2 then .inl (c x.1)
  else .inr (increasingPair c x h)

private theorem pairColor_eq {c : V → Fin k} {x y : V × V}
    (h : pairColor c x = pairColor c y) :
    x = y ∨ (c x.1 = c y.2 ∧ c x.2 = c y.1) := by
  unfold pairColor at h
  split at h <;> split at h
  next hx hy =>
    have he := Sum.inl.inj h
    exact Or.inr ⟨he.trans hy, hx.symm.trans he⟩
  next => cases h
  next => cases h
  next hx hy =>
    have he := congrArg Subtype.val (Sum.inr.inj h)
    clear h
    unfold increasingPair at he
    split at he <;> split at he
    · exact Or.inl he
    · exact Or.inr ⟨congrArg (c ∘ Prod.fst) he, congrArg (c ∘ Prod.snd) he⟩
    · exact Or.inr ⟨congrArg (c ∘ Prod.snd) he, congrArg (c ∘ Prod.fst) he⟩
    · exact Or.inl (Prod.swap_injective he)

private theorem palette_card [Finite V] (c : V → Fin k) :
    Nat.card (Palette c) = colorBound k c := by
  simp [colorBound, Nat.card_sum]

private theorem crossed_upper [Fintype V] (c : V → Fin k)
    (hc : ∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) :
    (crossed G H).chromaticNumber ≤ colorBound k c := by
  let C : (crossed G H).Coloring (Palette c) := Coloring.mk (pairColor c) (by
    intro x y hadj hcolor
    rcases pairColor_eq hcolor with he | ⟨h₁, h₂⟩
    · exact hadj.1 he
    · rcases hadj.2 with h | h
      · exact hc _ _ h h₁
      · exact hc _ _ h h₂)
  have hcard : Fintype.card (Palette c) = colorBound k c := by
    rw [← Nat.card_eq_fintype_card, palette_card]
  rw [← hcard]
  exact C.colorable.chromaticNumber_le

private theorem crossed_lower [Fintype V] (c : V → Fin k)
    (hsurj : Function.Surjective c) (hc : ∀ x y, (G ⊔ H).Adj x y ↔ c x ≠ c y) :
    (colorBound k c : ℕ∞) ≤ (crossed G H).chromaticNumber := by
  choose rep hrep using hsurj
  let vertex : Palette c → V × V
    | .inl i => (rep i, rep i)
    | .inr x => x.val
  have hleft : Function.LeftInverse (pairColor c) vertex := by
    intro i
    cases i with
    | inl i => simp [vertex, pairColor, hrep]
    | inr x =>
      have hx := x.property
      simp [vertex, pairColor, increasingPair, hx, ne_of_lt hx]
  have hsorted (i : Palette c) : c (vertex i).1 ≤ c (vertex i).2 := by
    cases i with
    | inl i => exact le_rfl
    | inr x => exact x.property.le
  apply le_chromaticNumber_of_pairwise_adj (G := crossed G H)
    (n := colorBound k c) (le_of_eq (palette_card c).symm) vertex
  intro i j hij
  refine ⟨fun he => hij (hleft.injective he), ?_⟩
  change (G ⊔ H).Adj (vertex i).1 (vertex j).2 ∨
    (G ⊔ H).Adj (vertex i).2 (vertex j).1
  rw [hc, hc]
  by_contra! h
  have hi : c (vertex i).1 = c (vertex i).2 :=
    le_antisymm (hsorted i) (by rw [h.1, h.2]; exact hsorted j)
  have hj : c (vertex j).1 = c (vertex j).2 := h.2.symm.trans (hi.symm.trans h.1)
  have he : pairColor c (vertex i) = pairColor c (vertex j) := by
    simp [pairColor, hi, hj, hi.symm.trans h.1]
  exact hij ((hleft i).symm.trans (he.trans (hleft j)))

private theorem raw_has_loop :
    (∃ x, rawAdjacent G H x x) ↔ ∃ a b, (G ⊔ H).Adj a b := by
  constructor
  · rintro ⟨⟨a, b⟩, h | h⟩
    · exact ⟨a, b, h⟩
    · exact ⟨b, a, h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨(a, b), Or.inl h⟩

private theorem raw_colorable :
    (∃ (k : ℕ) (f : V × V → Fin k), ∀ x y, rawAdjacent G H x y → f x ≠ f y) ↔
    ¬ ∃ a b, (G ⊔ H).Adj a b := by
  constructor
  · rintro ⟨k, f, hf⟩ h
    obtain ⟨x, hx⟩ := raw_has_loop.mpr h
    exact hf x x hx rfl
  · intro h
    refine ⟨1, fun _ => 0, fun x y hxy => ?_⟩
    rcases hxy with hadj | hadj
    · exact False.elim (h ⟨x.1, y.2, hadj⟩)
    · exact False.elim (h ⟨x.2, y.1, hadj⟩)

private theorem diagonal_le :
    (G ⊔ H).chromaticNumber ≤ (crossed G H).chromaticNumber := by
  apply chromaticNumber_mono_of_hom
  refine ⟨fun v => (v, v), ?_⟩
  intro a b h
  exact ⟨fun he => (G ⊔ H).ne_of_adj h (congrArg Prod.fst he), Or.inl h⟩

end OMA.P_mo_470456

open OMA.P_mo_470456

theorem OMA.solution : type_of% @OMA.S_mo_470456.main := by
  intro V _ G H
  refine ⟨raw_has_loop, raw_colorable, diagonal_le, fun _ c => crossed_upper c, ?_⟩
  intro k c hsurj hc
  exact le_antisymm (crossed_upper c fun x y => (hc x y).mp)
    (crossed_lower c hsurj hc)
