import OMAStatements.S_mo_84793
import Mathlib

namespace OMA.P_mo_84793

private theorem evaluation_at_point {X L : Type*} [CompleteLinearOrder L] [Nontrivial L]
    (E : (X → L) → L)
    (hSup : ∀ S : Set (X → L), E (sSup S) = sSup (E '' S))
    (hInf : ∀ f g, E (f ⊓ g) = E f ⊓ E g)
    (hConst : ∀ c : L, E (fun _ : X ↦ c) = c) :
    ∃ x : X, ∀ f, E f = f x := by
  classical
  have hTop : E ⊤ = ⊤ := hConst ⊤
  have hBot : E ⊥ = ⊥ := hConst ⊥
  have hJoin (f g : X → L) : E (f ⊔ g) = E f ⊔ E g := by
    simpa only [sSup_pair, Set.image_pair] using hSup {f, g}
  let a (x z : X) : L := if z = x then ⊤ else ⊥
  let b (x z : X) : L := if z = x then ⊥ else ⊤
  have hEnds (x : X) : E (a x) = ⊥ ∨ E (a x) = ⊤ := by
    have habInf : a x ⊓ b x = ⊥ := by
      funext z
      by_cases hz : z = x <;> simp [a, b, hz]
    have habJoin : a x ⊔ b x = ⊤ := by
      funext z
      by_cases hz : z = x <;> simp [a, b, hz]
    rcases le_total (E (a x)) (E (b x)) with h | h
    · left
      rw [← inf_eq_left.mpr h, ← hInf, habInf, hBot]
    · right
      rw [← sup_eq_left.mpr h, ← hJoin, habJoin, hTop]
  have hCover : (⨆ x, a x) = ⊤ := by
    apply top_unique
    intro z
    rw [iSup_apply]
    simpa only [Pi.top_apply, a, if_pos rfl] using le_iSup (fun x ↦ a x z) z
  have hImageCover : (⨆ x, E (a x)) = ⊤ := by
    rw [← sSup_range, Set.range_comp', ← hSup, sSup_range, hCover, hTop]
  obtain ⟨x, hx⟩ : ∃ x : X, E (a x) = ⊤ := by
    by_contra! h
    have hZero (x : X) : E (a x) = ⊥ := (hEnds x).resolve_right (h x)
    simp only [hZero, iSup_bot] at hImageCover
    exact bot_ne_top hImageCover
  refine ⟨x, fun f ↦ ?_⟩
  have hMask : a x ⊓ f = a x ⊓ (fun _ : X ↦ f x) := by
    funext z
    by_cases hz : z = x
    · subst z
      rfl
    · simp [a, hz]
  have h := congrArg E hMask
  simpa only [hInf, hx, hConst, top_inf_eq] using h

end OMA.P_mo_84793

theorem OMA.solution : type_of% @OMA.S_mo_84793.main := by
  classical
  intro n hn X Y F
  letI : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  constructor
  · rintro ⟨g, hg, _⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S
      funext y
      rw [hg (sSup S), Function.comp_apply, sSup_apply_eq_sSup_image,
        sSup_apply_eq_sSup_image, Set.image_image]
      congr 1
      exact Set.image_congr' fun f ↦ (congrFun (hg f) y).symm
    · funext y
      simp only [hg, Function.comp_apply, Pi.top_apply]
    · intro f g'
      funext y
      simp only [hg, Function.comp_apply, Pi.inf_apply]
    · intro σ f
      funext y
      simp only [hg, Function.comp_apply]
  · rintro ⟨hSup, hTop, hInf, hPerm⟩
    have hConst (c : Fin (n + 1)) : F (fun _ : X ↦ c) = (fun _ : Y ↦ c) := by
      simpa only [hTop, Function.comp_def, Pi.top_apply, Equiv.swap_apply_left] using
        hPerm (Equiv.swap ⊤ c) ⊤
    have hPoint (y : Y) : ∃ x : X, ∀ f, F f y = f x := by
      refine OMA.P_mo_84793.evaluation_at_point (fun f ↦ F f y) ?_ ?_ ?_
      · intro S
        rw [hSup S, sSup_apply_eq_sSup_image, Set.image_image]
      · intro f g
        exact congrFun (hInf f g) y
      · intro c
        exact congrFun (hConst c) y
    choose g hg using hPoint
    refine ⟨g, fun f ↦ funext (fun y ↦ hg y f), ?_⟩
    intro g' hg'
    funext y
    by_contra hne
    let f (x : X) : Fin (n + 1) := if x = g y then ⊤ else ⊥
    have heq : f (g y) = f (g' y) := (hg y f).symm.trans (congrFun (hg' f) y)
    exact top_ne_bot (by simpa only [f, if_pos rfl, if_neg hne] using heq)
