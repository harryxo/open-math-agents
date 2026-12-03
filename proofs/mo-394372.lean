import OMAStatements.S_mo_394372
import Mathlib

open Set MeasureTheory
open OMA.S_mo_394372

namespace OMA.P_mo_394372

universe u

theorem one_point : IsTestSpace PUnit.{u + 1} := by
  let S : Set (PEmpty.{u + 1} → Bool) := univ
  let : Unique S :=
    { default := ⟨fun _ => false, mem_univ _⟩
      uniq := fun _ => Subtype.ext (funext fun i => PEmpty.elim i) }
  exact Or.inr ⟨PEmpty.{u + 1}, S, ⟨MeasurableEquiv.ofUniqueOfUnique _ _⟩⟩

theorem proper : ¬ @IsTestSpace (ULift.{u} (Fin 3)) ⊥ := by
  let : MeasurableSpace (ULift.{u} (Fin 3)) := ⊥
  intro h
  rcases (show IsTestSpace (ULift.{u} (Fin 3)) from h) with h | h
  · obtain ⟨e⟩ := h
    have h := Fintype.card_congr (@MeasurableEquiv.toEquiv _ _ ⊥ ⊥ e)
    simp at h
  · obtain ⟨I, S, ⟨e⟩⟩ := h
    let a : ULift.{u} (Fin 3) := ⟨0⟩
    let b : ULift.{u} (Fin 3) := ⟨1⟩
    have hab : a ≠ b := by decide
    apply hab
    apply e.injective
    apply Subtype.ext
    funext i
    have hi : Measurable[⊥] (fun x => (e x).val i) :=
      ((measurable_pi_apply i).comp measurable_subtype_coe).comp e.measurable
    obtain ⟨c, hc⟩ := eq_const_of_measurable_bot hi
    exact (congrFun hc a).trans (congrFun hc b).symm

def pairMap {X : Type u} (a b : X) (i : ULift.{u} Bool) : X :=
  if i.down then a else b

theorem measurable_pairMap_iff {X : Type u} [MeasurableSpace X] (a b : X) :
    Measurable[⊥] (pairMap a b) ↔ ∀ s, MeasurableSet s → (a ∈ s ↔ b ∈ s) := by
  constructor
  · intro hm s hs
    change (ULift.up true ∈ pairMap a b ⁻¹' s ↔ ULift.up false ∈ pairMap a b ⁻¹' s)
    rcases MeasurableSpace.measurableSet_bot_iff.mp (hm hs) with h | h <;> simp [h]
  · intro h s hs
    apply MeasurableSpace.measurableSet_bot_iff.mpr
    by_cases ha : a ∈ s
    · right
      have hb := (h s hs).mp ha
      ext i
      rcases i with ⟨i⟩
      cases i <;> simp [pairMap, ha, hb]
    · left
      have hb : b ∉ s := fun hb => ha ((h s hs).mpr hb)
      ext i
      rcases i with ⟨i⟩
      cases i <;> simp [pairMap, ha, hb]

theorem detectable (X Y : Type u) [MeasurableSpace X] [MeasurableSpace Y] (f : X → Y)
    (hTest : ∀ (A : Type u) [MeasurableSpace A], IsTestSpace A →
      ∀ a : A → X, Measurable a → Measurable (f ∘ a)) :
    Measurable f := by
  classical
  let I := {s : Set X // MeasurableSet s}
  let e : X → I → Bool := fun x t => decide (x ∈ t.val)
  have he : Measurable e := by
    apply measurable_pi_iff.mpr
    intro t
    apply measurable_to_bool
    have hw : (fun x => e x t) ⁻¹' {true} = t.val := by
      ext x
      simp [e]
    rw [hw]
    exact t.property
  let A := range e
  let q : X → A := fun x => ⟨e x, mem_range_self x⟩
  have hq : Measurable q := he.subtype_mk
  let r : A → X := fun z => z.property.choose
  have hr_eq (z : A) : e (r z) = z.val := z.property.choose_spec
  have hcoord (z : A) (i : I) : z.val i = true ↔ r z ∈ i.val := by
    rw [← hr_eq z]
    simp [e]
  have hr : Measurable r := by
    intro s hs
    let i : I := ⟨s, hs⟩
    have hp : Measurable (fun z : A => z.val i) :=
      (measurable_pi_apply i).comp measurable_subtype_coe
    have hw : r ⁻¹' s = (fun z : A => z.val i) ⁻¹' {true} := by
      ext z
      exact (hcoord z i).symm
    rw [hw]
    exact hp (MeasurableSet.singleton true)
  have hfr : Measurable (f ∘ r) :=
    hTest A (Or.inr ⟨I, A, ⟨MeasurableEquiv.refl A⟩⟩) r hr
  have hfiber (x : X) (s : Set Y) (hs : MeasurableSet s) :
      f x ∈ s ↔ f (r (q x)) ∈ s := by
    have hm : Measurable[⊥] (pairMap x (r (q x))) := by
      apply (measurable_pairMap_iff _ _).mpr
      intro t ht
      simpa [q, e] using hcoord (q x) (⟨t, ht⟩ : I)
    have hm' := @hTest (ULift.{u} Bool) ⊥
      (Or.inl ⟨@MeasurableEquiv.refl _ ⊥⟩) _ hm
    have hcomp : f ∘ pairMap x (r (q x)) = pairMap (f x) (f (r (q x))) := by
      funext i
      rcases i with ⟨i⟩
      cases i <;> rfl
    have hp : Measurable[⊥] (pairMap (f x) (f (r (q x)))) := by
      rw [← hcomp]
      exact hm'
    exact (measurable_pairMap_iff _ _).mp hp s hs
  intro s hs
  have hw : f ⁻¹' s = ((f ∘ r) ∘ q) ⁻¹' s := by
    ext x
    exact hfiber x s hs
  rw [hw]
  exact (hfr.comp hq) hs

end OMA.P_mo_394372

theorem OMA.solution : type_of% @OMA.S_mo_394372.main := by
  refine ⟨OMA.P_mo_394372.one_point, OMA.P_mo_394372.proper, ?_⟩
  intro X Y _ _ f
  exact ⟨fun hf _ _ _ _ ha => hf.comp ha, OMA.P_mo_394372.detectable X Y f⟩
