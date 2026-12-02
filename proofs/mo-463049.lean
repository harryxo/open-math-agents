import OMAStatements.S_mo_463049
import Mathlib

namespace OMA.P_mo_463049

open OMA.S_mo_463049

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]

private theorem relabel_rangeRestrict (g : G) (h : H) (f : X → Y) :
    relabel ((MulAction.toPermHom G X).rangeRestrict g)
      ((MulAction.toPermHom H Y).rangeRestrict h) f = relabel g h f :=
  rfl

private theorem countFixed (P : (X → Y) → Prop)
    (hP : ∀ (g : PermImage G X) (h : PermImage H Y) (f : X → Y), P f → P (relabel g h f))
    (q : PermImage G X × PermImage H Y) :
    letI := admissibleAction P hP
    Nat.card (MulAction.fixedBy {f : X → Y // P f} q) =
      Nat.card {f : X → Y // P f ∧ ∀ x, f (q.1.val x) = q.2.val (f x)} := by
  letI := admissibleAction P hP
  have fixed_iff (f : {f : X → Y // P f}) :
      f ∈ MulAction.fixedBy {f : X → Y // P f} q ↔
        ∀ x, f.val (q.1.val x) = q.2.val (f.val x) := by
    rw [MulAction.mem_fixedBy]
    constructor
    · intro hf x
      have hx := congrFun (congrArg Subtype.val hf) (q.1.val x)
      change q.2.val (f.val (q.1.val.symm (q.1.val x))) = f.val (q.1.val x) at hx
      simpa using hx.symm
    · intro hf
      apply Subtype.ext
      funext x
      change q.2.val (f.val (q.1.val.symm x)) = f.val x
      simpa using (hf (q.1.val.symm x)).symm
  exact Nat.card_congr {
    toFun := fun f => ⟨f.val.val, f.val.property, (fixed_iff f.val).mp f.property⟩
    invFun := fun f => ⟨⟨f.val, f.property.1⟩, (fixed_iff _).mpr f.property.2⟩
    left_inv := by intro f; rfl
    right_inv := by intro f; rfl
  }

private theorem enumeration (G H X Y : Type*) [Group G] [Group H]
    [Fintype X] [Fintype Y] [MulAction G X] [MulAction H Y]
    (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)) :
    Nat.card (admissibleOrbits P hP) = orbitCountFormula G H P := by
  classical
  let A := PermImage G X
  let B := PermImage H Y
  let S := {f : X → Y // P f}
  letI := admissibleAction P hP
  have hPI (g : A) (h : B) (f : X → Y) (hf : P f) : P (relabel g h f) := by
    obtain ⟨g', rfl⟩ := (MulAction.toPermHom G X).rangeRestrict_surjective g
    obtain ⟨h', rfl⟩ := (MulAction.toPermHom H Y).rangeRestrict_surjective h
    rw [relabel_rangeRestrict]
    exact hP g' h' f hf
  letI := admissibleAction P hPI
  have smul_image (g : G) (h : H) (f : S) :
      ((MulAction.toPermHom G X).rangeRestrict g, (MulAction.toPermHom H Y).rangeRestrict h) • f =
        ((g, h) : G × H) • f :=
    Subtype.ext (relabel_rangeRestrict g h f.val)
  have orbitRel_eq : MulAction.orbitRel (G × H) S = MulAction.orbitRel (A × B) S := by
    apply Setoid.ext
    intro f t
    change (∃ p : G × H, p • t = f) ↔ (∃ q : A × B, q • t = f)
    constructor
    · rintro ⟨⟨g, h⟩, hf⟩
      exact ⟨((MulAction.toPermHom G X).rangeRestrict g,
        (MulAction.toPermHom H Y).rangeRestrict h), (smul_image g h t).trans hf⟩
    · rintro ⟨⟨g, h⟩, hf⟩
      obtain ⟨g', rfl⟩ := (MulAction.toPermHom G X).rangeRestrict_surjective g
      obtain ⟨h', rfl⟩ := (MulAction.toPermHom H Y).rangeRestrict_surjective h
      exact ⟨(g', h'), (smul_image g' h' t).symm.trans hf⟩
  letI := Fintype.ofFinite (A × B)
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient (A × B) S)
  letI (q : A × B) : Fintype (MulAction.fixedBy S q) := Fintype.ofFinite _
  have hsum :
      (∑ q : A × B,
        Nat.card {f : X → Y // P f ∧ ∀ x, f (q.1.val x) = q.2.val (f x)}) =
      Nat.card (MulAction.orbitRel.Quotient (A × B) S) * Nat.card (A × B) := calc
    _ = ∑ q : A × B, Fintype.card (MulAction.fixedBy S q) := by
      apply Finset.sum_congr rfl
      intro q _
      exact (countFixed (G := G) (H := H) P hPI q).symm.trans Nat.card_eq_fintype_card
    _ = _ := by
      simpa only [Nat.card_eq_fintype_card] using
        MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (A × B) S
  change Nat.card (Quotient (MulAction.orbitRel (G × H) S)) =
    (∑ q : A × B,
      Nat.card {f : X → Y // P f ∧ ∀ x, f (q.1.val x) = q.2.val (f x)}) / Nat.card (A × B)
  rw [orbitRel_eq, hsum, Nat.mul_div_cancel _ Nat.card_pos]

end OMA.P_mo_463049

theorem OMA.solution : type_of% @OMA.S_mo_463049.main := by
  exact OMA.P_mo_463049.enumeration
