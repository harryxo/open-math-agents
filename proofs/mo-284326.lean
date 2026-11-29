import OMAStatements.S_mo_284326
import Mathlib

namespace OMA.P_mo_284326

variable {α : Type*} {β : Type*}

/-- Functions invariant under a set of generators are invariant under the generated subgroup. -/
theorem inv_closure (S : Set (Equiv.Perm α)) (s : α → β)
    (hs : ∀ g ∈ S, ∀ j, s (g j) = s j) :
    ∀ g ∈ Subgroup.closure S, ∀ j, s (g j) = s j := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hs x hx
  | one => intro j; rfl
  | mul x y _ _ hx hy => intro j; simp only [Equiv.Perm.coe_mul, Function.comp_apply]; rw [hx, hy]
  | inv x _ hx =>
    intro j
    have := hx (x⁻¹ j)
    have e : x (x⁻¹ j) = j := x.apply_symm_apply j
    rw [e] at this
    exact this.symm

/-- Invariant functions correspond to functions on the orbit space. -/
def equivQuot (H : Subgroup (Equiv.Perm α)) (P : (α → β) → Prop)
    (hP : ∀ s, P s ↔ ∀ g ∈ H, ∀ j, s (g j) = s j) :
    {s : α → β // P s} ≃ (MulAction.orbitRel.Quotient H α → β) where
  toFun s := Quotient.lift s.1 (by
    rintro a b ⟨g, hg⟩
    have := (hP s.1).1 s.2 g.1 g.2 b
    rw [← hg]
    exact this)
  invFun f := ⟨fun a => f (Quotient.mk _ a), by
    rw [hP]
    intro g hg j
    congr 1
    apply Quotient.sound
    exact ⟨⟨g, hg⟩, rfl⟩⟩
  left_inv s := by
    ext a
    rfl
  right_inv f := by
    funext q
    induction q using Quotient.inductionOn
    rfl

end OMA.P_mo_284326

open OMA.P_mo_284326 in
theorem OMA.solution : type_of% @OMA.S_mo_284326.main := by
  intro N n π
  let S : Set (Equiv.Perm (Fin (2 * n))) := {π, Fin.revPerm}
  let H := Subgroup.closure S
  have hP : ∀ s : Fin (2 * n) → Fin N,
      ((∀ j, s (Fin.rev j) = s j) ∧ ∀ j, s (π j) = s j) ↔
        ∀ g ∈ H, ∀ j, s (g j) = s j := by
    intro s
    constructor
    · rintro ⟨h1, h2⟩
      apply inv_closure S s
      intro g hg
      rcases hg with rfl | rfl
      · exact h2
      · exact h1
    · intro h
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have := h Fin.revPerm (Subgroup.subset_closure (by simp [S])) j
        simpa using this
      · exact h π (Subgroup.subset_closure (by simp [S])) j
  rw [Fintype.card_eq_nat_card, Nat.card_congr (equivQuot H _ hP), Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin N), Fintype.card_fin]
