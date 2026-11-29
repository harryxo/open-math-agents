import OMAStatements.S_mo_294690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_294690.main := by
  intro R _ I _
  apply existsUnique_congr
  intro J
  let q := Ideal.Quotient.mk J
  let S := I.map q
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hker : Ideal.comap q ⊥ = J := by
    rw [← RingHom.ker_eq_comap_bot]
    exact Ideal.mk_ker
  have hbot (K : Ideal R) : K.map q = ⊥ ↔ K ≤ J := by
    rw [eq_bot_iff, Ideal.map_le_iff_le_comap, hker]
  change (¬ I ≤ J ∧ ∀ K : Ideal R, J < K → I ≤ K) ↔
    IsAtom S ∧ ∀ L : Ideal (R ⧸ J), L ≠ ⊥ → ¬ Disjoint S L
  constructor
  · rintro ⟨havoid, hmax⟩
    have hS : S ≠ ⊥ := fun heq => havoid ((hbot I).mp heq)
    have hleast (L : Ideal (R ⧸ J)) (hL : L ≠ ⊥) : S ≤ L := by
      have hlt := (Ideal.orderEmbeddingOfSurjective q hq).strictMono (bot_lt_iff_ne_bot.mpr hL)
      change Ideal.comap q ⊥ < Ideal.comap q L at hlt
      rw [hker] at hlt
      exact Ideal.map_le_iff_le_comap.mpr (hmax _ hlt)
    have hatom : IsAtom S := isAtom_iff_le_of_ge.mpr ⟨hS, fun L hL _ => hleast L hL⟩
    exact ⟨hatom, fun L hL => hatom.not_disjoint_iff_le.mpr (hleast L hL)⟩
  · rintro ⟨hatom, hessential⟩
    refine ⟨fun h => hatom.ne_bot ((hbot I).mpr h), ?_⟩
    intro K hK
    have hkmap : K.map q ≠ ⊥ := fun h => (not_le_of_gt hK) ((hbot K).mp h)
    have hle := Ideal.map_le_iff_le_comap.mp
      (hatom.not_disjoint_iff_le.mp (hessential (K.map q) hkmap))
    rwa [Ideal.comap_map_of_surjective q hq, hker, sup_eq_left.mpr hK.le] at hle
