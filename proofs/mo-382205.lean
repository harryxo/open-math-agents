import OMAStatements.S_mo_382205
import Mathlib

open OMA.S_mo_382205 Set

namespace OMA.P_mo_382205

private def gap {P : Type*} [PartialOrder P] (lo hi : LowerSet P) : Set P :=
  (hi : Set P) \ (lo : Set P)

private theorem boolean_iff_antichain {P : Type*} [PartialOrder P] {lo hi : LowerSet P} :
    BooleanInterval lo hi ↔ lo ≤ hi ∧ IsAntichain (· ≤ ·) (gap lo hi) := by
  classical
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro p hp q hq hne hpq
    let x := lo ⊔ LowerSet.Iic p
    have hxhi : x ≤ hi := sup_le h.1 (fun _ hr => hi.lower hr hp.1)
    obtain ⟨y, hmeet, hjoin⟩ := h.2 x le_sup_left hxhi
    have hqx : q ∉ x := by
      intro hx
      rcases hx with hqlo | hqp
      · exact hq.2 hqlo
      · exact hne (le_antisymm hpq hqp)
    have hqxy : q ∈ x ⊔ y := hjoin.symm ▸ hq.1
    have hqy : q ∈ y := hqxy.resolve_left hqx
    have hpxy : p ∈ x ⊓ y := ⟨Or.inr le_rfl, y.lower hpq hqy⟩
    exact hp.2 (hmeet ▸ hpxy)
  · rintro ⟨hle, hant⟩
    refine ⟨hle, fun x hlo hhi => ?_⟩
    let y : LowerSet P := ⟨{p | p ∈ lo ∨ (p ∈ hi ∧ p ∉ x)}, by
      intro q p hpq hq
      rcases hq with hql | ⟨hqh, hqx⟩
      · exact Or.inl (lo.lower hpq hql)
      · by_cases hpl : p ∈ lo
        · exact Or.inl hpl
        · have hph := hi.lower hpq hqh
          refine Or.inr ⟨hph, fun hpx => ?_⟩
          have heq := hant.eq ⟨hph, hpl⟩ ⟨hqh, fun hql => hqx (hlo hql)⟩ hpq
          exact hqx (heq ▸ hpx)⟩
    refine ⟨y, ?_, ?_⟩
    · ext p
      change (p ∈ x ∧ (p ∈ lo ∨ (p ∈ hi ∧ p ∉ x))) ↔ p ∈ lo
      exact ⟨fun h => h.2.elim id (fun h' => (h'.2 h.1).elim), fun h => ⟨hlo h, Or.inl h⟩⟩
    · ext p
      change (p ∈ x ∨ (p ∈ lo ∨ (p ∈ hi ∧ p ∉ x))) ↔ p ∈ hi
      exact ⟨fun h => h.elim (fun hx => hhi hx) (fun h' => h'.elim (fun hl => hle hl) And.left),
        fun h => by
        by_cases hp : p ∈ x
        · exact Or.inl hp
        · exact Or.inr (Or.inr ⟨h, hp⟩)⟩

private def maximalPoints {P : Type*} [PartialOrder P] (a : LowerSet P) : Set P :=
  {p | Maximal (· ∈ a) p}

private theorem maximalPoints_antichain {P : Type*} [PartialOrder P] (a : LowerSet P) :
    IsAntichain (· ≤ ·) (maximalPoints a) := by
  intro p hp q hq hne hpq
  exact hne (le_antisymm hpq (hp.2 hq.1 hpq))

private def trim {P : Type*} [PartialOrder P] (a : LowerSet P) : LowerSet P :=
  ⟨{p | p ∈ a ∧ p ∉ maximalPoints a}, by
    intro q p hpq hq
    refine ⟨a.lower hpq hq.1, fun hpm => ?_⟩
    have hqp := hpm.2 hq.1 hpq
    exact hq.2 ((le_antisymm hpq hqp) ▸ hpm)⟩

private theorem trim_le {P : Type*} [PartialOrder P] (a : LowerSet P) : trim a ≤ a :=
  fun _ h => h.1

private theorem gap_trim {P : Type*} [PartialOrder P] (a : LowerSet P) :
    gap (trim a) a = maximalPoints a := by
  classical
  ext p
  change (p ∈ a ∧ ¬ (p ∈ a ∧ p ∉ maximalPoints a)) ↔ p ∈ maximalPoints a
  constructor
  · rintro ⟨h, hn⟩
    by_contra hm
    exact hn ⟨h, hm⟩
  · intro h
    exact ⟨h.prop, fun ht => ht.2 h⟩

private theorem boolean_trim {P : Type*} [PartialOrder P] (a : LowerSet P) :
    BooleanInterval (trim a) a :=
  boolean_iff_antichain.mpr ⟨trim_le a, gap_trim a ▸ maximalPoints_antichain a⟩

private theorem gap_subset_maximal {P : Type*} [PartialOrder P] {lo a : LowerSet P}
    (h : BooleanInterval lo a) : gap lo a ⊆ maximalPoints a := by
  intro p hp
  refine ⟨hp.1, fun q hq hpq => ?_⟩
  have hqlo : q ∉ lo := fun hqlo => hp.2 (lo.lower hpq hqlo)
  exact ((boolean_iff_antichain.mp h).2.eq hp ⟨hq, hqlo⟩ hpq).ge

private theorem lower_criterion {P : Type*} [PartialOrder P] [Finite P] (a : LowerSet P) :
    (∀ p, ∃ q ∈ maximalPoints a, p ≤ q ∨ q ≤ p) ↔
    ∃ lo, MaximalBooleanInterval lo a := by
  classical
  constructor
  · intro hmax
    refine ⟨trim a, boolean_trim a, ?_⟩
    intro lo hi hb hlo hhi
    have ha : IsAntichain (· ≤ ·) (gap lo hi) := (boolean_iff_antichain.mp hb).2
    have hg : maximalPoints a ⊆ gap lo hi := by
      rw [← gap_trim]
      exact fun _ h => ⟨hhi h.1, fun hm => h.2 (hlo hm)⟩
    have hsub : gap lo hi ⊆ maximalPoints a := by
      intro p hp
      obtain ⟨q, hq, hpq | hqp⟩ := hmax p
      · exact (ha.eq hp (hg hq) hpq).symm ▸ hq
      · exact (ha.eq (hg hq) hp hqp) ▸ hq
    constructor
    · refine le_antisymm hlo ?_
      intro p hp
      by_contra hp'
      exact hp.2 (hsub ⟨hhi hp.1, hp'⟩)
    · refine le_antisymm ?_ hhi
      intro p hp
      by_contra hp'
      have hplo : p ∉ lo := fun h => hp' (trim_le a (hlo h))
      exact hp' (hsub ⟨hp, hplo⟩).prop
  · rintro ⟨lo, hb⟩
    have hlo : trim a ≤ lo := by
      intro p hp
      by_contra hp'
      exact hp.2 (gap_subset_maximal hb.1 ⟨hp.1, hp'⟩)
    have heq := (hb.2 (trim a) a (boolean_trim a) hlo le_rfl).1
    rw [← heq] at hb
    by_contra h
    let bad : Set P := {p | ¬ ∃ q ∈ maximalPoints a, p ≤ q ∨ q ≤ p}
    obtain ⟨p, hp⟩ := not_forall.mp h
    obtain ⟨x, hx⟩ := bad.toFinite.exists_minimal ⟨p, hp⟩
    have hxb : x ∈ bad := hx.prop
    have hxout : x ∉ a := by
      intro hxa
      obtain ⟨q, hxq, hq⟩ := Finite.exists_le_maximal hxa
      exact hxb ⟨q, hq, Or.inl hxq⟩
    have hbelow (z : P) (hz : z < x) : z ∈ trim a := by
      have hn : z ∉ bad := hx.not_prop_of_lt hz
      obtain ⟨q, hq, hzq | hqz⟩ := not_not.mp hn
      · have hza : z ∈ a := a.lower hzq hq.prop
        refine ⟨hza, fun hzm => ?_⟩
        have he := le_antisymm hzq (hzm.2 hq.prop hzq)
        exact hxb ⟨q, hq, Or.inr (he ▸ hz.le)⟩
      · exact (hxb ⟨q, hq, Or.inr (hqz.trans hz.le)⟩).elim
    let hi := a ⊔ LowerSet.Iic x
    have hsubset : gap (trim a) hi ⊆ insert x (maximalPoints a) := by
      intro z hz
      rcases hz.1 with hza | hzx
      · refine Or.inr ?_
        rw [← gap_trim]
        exact ⟨hza, hz.2⟩
      · rcases eq_or_lt_of_le hzx with he | hlt
        · exact Or.inl he
        · exact (hz.2 (hbelow z hlt)).elim
    have hant : IsAntichain (· ≤ ·) (insert x (maximalPoints a)) :=
      (maximalPoints_antichain a).insert
        (by intro q hq _ hqx; exact hxb ⟨q, hq, Or.inr hqx⟩)
        (by intro q hq _ hxq; exact hxb ⟨q, hq, Or.inl hxq⟩)
    have hlarge : BooleanInterval (trim a) hi :=
      boolean_iff_antichain.mpr ⟨(trim_le a).trans le_sup_left, hant.subset hsubset⟩
    have hieq := (hb.2 (trim a) hi hlarge le_rfl le_sup_left).2
    exact hxout (hieq ▸ (show x ∈ hi from Or.inr le_rfl))

private theorem boolean_map {L M : Type*} [Lattice L] [Lattice M] (e : L ≃o M)
    {lo hi : L} (h : BooleanInterval lo hi) : BooleanInterval (e lo) (e hi) := by
  refine ⟨e.monotone h.1, ?_⟩
  intro x hlo hhi
  obtain ⟨y, hmeet, hjoin⟩ := h.2 (e.symm x)
    (by simpa using e.symm.monotone hlo) (by simpa using e.symm.monotone hhi)
  exact ⟨e y, by simpa using congrArg e hmeet, by simpa using congrArg e hjoin⟩

private theorem maximal_boolean_map {L M : Type*} [Lattice L] [Lattice M] (e : L ≃o M)
    {lo hi : L} (h : MaximalBooleanInterval lo hi) : MaximalBooleanInterval (e lo) (e hi) := by
  refine ⟨boolean_map e h.1, ?_⟩
  intro b a hb hb' ha'
  obtain ⟨he₁, he₂⟩ := h.2 (e.symm b) (e.symm a) (boolean_map e.symm hb)
    (by simpa using e.symm.monotone hb') (by simpa using e.symm.monotone ha')
  exact ⟨by simpa using congrArg e he₁, by simpa using congrArg e he₂⟩

end OMA.P_mo_382205

open OMA.P_mo_382205

theorem OMA.solution : type_of% @OMA.S_mo_382205.main := by
  intro L _ _ _ a
  classical
  let : Fintype L := Fintype.ofFinite L
  let e := OrderIso.lowerSetSupIrred (α := L)
  change (∀ p, ∃ q ∈ maximalPoints (e a), p ≤ q ∨ q ≤ p) ↔ _
  rw [lower_criterion]
  constructor
  · rintro ⟨lo, hlo⟩
    exact ⟨e.symm lo, by simpa using maximal_boolean_map e.symm hlo⟩
  · rintro ⟨lo, hlo⟩
    exact ⟨e lo, maximal_boolean_map e hlo⟩
