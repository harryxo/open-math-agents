import OMAStatements.S_mo_186126
import Mathlib

namespace OMA.P_mo_186126

open S_mo_186126.CorridorCount S_mo_186126.CorridorGrid S_mo_186126.CorridorSampling
open scoped Classical

section Counting

variable {E : Type*}

private theorem count_split (F : Finset (Finset E)) (p : Finset E → Prop) :
    (F.card : ℤ) - ((F.filter p).card : ℤ) = ((F.filter fun T => ¬p T).card : ℤ) := by
  have h := Finset.card_filter_add_card_filter_not (s := F) p
  omega

private noncomputable def family (F : Finset (Finset E)) (required deleted : List E) :
    Finset (Finset E) :=
  F.filter fun T => fits T required deleted

private theorem mem_family {F : Finset (Finset E)} {T : Finset E} {required deleted : List E} :
    T ∈ family F required deleted ↔ T ∈ F ∧ fits T required deleted :=
  Finset.mem_filter

variable [DecidableEq E]

private theorem family_omit (F : Finset (Finset E)) (required deleted : List E) (e : E) :
    family F required (e :: deleted) =
      (family F required deleted).filter (fun T => e ∉ T) := by
  ext T
  rw [mem_family, Finset.mem_filter, mem_family]
  simp [fits] <;> tauto

private theorem family_include (F : Finset (Finset E)) (required deleted : List E) (e : E) :
    family F (e :: required) deleted =
      (family F required deleted).filter (fun T => e ∈ T) := by
  ext T
  rw [mem_family, Finset.mem_filter, mem_family]
  simp [fits] <;> tauto

private theorem force_count (F : Finset (Finset E)) (oracle : List E → ℤ)
    (h : ∀ d, oracle d = ((family F [] d).card : ℤ)) (required deleted : List E) :
    force oracle required deleted = ((family F required deleted).card : ℤ) := by
  induction required generalizing deleted with
  | nil => exact h deleted
  | cons e es ih =>
    rw [force, ih, ih, family_omit, family_include]
    have hs := Finset.card_filter_add_card_filter_not (s := family F es deleted) (fun T => e ∈ T)
    omega

private def avoids (T : Finset E) (patterns : List (List E × List E)) : Prop :=
  ∀ p ∈ patterns, ¬fits T p.1 p.2

private theorem avoid_count (F : Finset (Finset E)) (oracle : List E → ℤ)
    (h : ∀ d, oracle d = ((family F [] d).card : ℤ))
    (patterns : List (List E × List E)) (required deleted : List E) :
    avoid oracle patterns required deleted =
      ((family (F.filter fun T => avoids T patterns) required deleted).card : ℤ) := by
  induction patterns generalizing required deleted with
  | nil => simpa [avoid, avoids] using force_count F oracle h required deleted
  | cons p ps ih =>
    let G := F.filter fun T => avoids T ps
    let C := family G required deleted
    have hBad : family G (p.1 ++ required) (p.2 ++ deleted) =
        C.filter (fun T => fits T p.1 p.2) := by
      ext T
      constructor
      · intro hT
        obtain ⟨hG, hr, hd⟩ := mem_family.mp hT
        exact Finset.mem_filter.mpr ⟨mem_family.mpr
          ⟨hG, fun e he => hr e (List.mem_append.mpr (Or.inr he)),
            fun e he => hd e (List.mem_append.mpr (Or.inr he))⟩,
          fun e he => hr e (List.mem_append.mpr (Or.inl he)),
          fun e he => hd e (List.mem_append.mpr (Or.inl he))⟩
      · intro hT
        obtain ⟨hC, hp, hq⟩ := Finset.mem_filter.mp hT
        obtain ⟨hG, hr, hd⟩ := mem_family.mp hC
        exact mem_family.mpr ⟨hG,
          fun e he => (List.mem_append.mp he).elim (hp e) (hr e),
          fun e he => (List.mem_append.mp he).elim (hq e) (hd e)⟩
    have hGood : family (F.filter fun T => avoids T (p :: ps)) required deleted =
        C.filter (fun T => ¬fits T p.1 p.2) := by
      ext T
      simp [C, G, family, avoids, and_assoc, and_left_comm]
      tauto
    rw [avoid, ih, ih, hGood]
    change (C.card : ℤ) - ((family G (p.1 ++ required) (p.2 ++ deleted)).card : ℤ) = _
    rw [hBad]
    exact count_split C (fun T => fits T p.1 p.2)

end Counting

section Grid

variable {r c : ℕ}

private theorem tree_subset {T : Finset (Edge r c)} (hT : T ∈ trees r c) :
    T ⊆ gridEdges r c :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1

private theorem ordinary_count (r c : ℕ) (deleted : List (Edge r c)) :
    ordinaryTreeCount r c deleted = ((family (trees r c) [] deleted).card : ℤ) := by
  unfold ordinaryTreeCount
  congr 2
  ext T
  simp only [family, trees, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_sdiff, List.mem_toFinset, fits, List.not_mem_nil, false_implies, implies_true,
    true_and]
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨⟨fun e he => (hs he).1, ht⟩, fun e hed he => (hs he).2 hed⟩
  · rintro ⟨⟨hs, ht⟩, hd⟩
    exact ⟨fun e he => ⟨hs he, fun hed => hd e hed he⟩, ht⟩

private theorem edge_adj_iff {T : Finset (Edge r c)} (hT : T ⊆ gridEdges r c)
    (v w : Cell r c) : (edgeGraph T).Adj v w ↔ s(v, w) ∈ T := by
  rw [edgeGraph, SimpleGraph.fromEdgeSet_adj]
  change (s(v, w) ∈ T ∧ v ≠ w) ↔ s(v, w) ∈ T
  refine and_iff_left_of_imp fun hw => ?_
  have h : s(v, w) ∈ gridEdges r c := hT hw
  exact (show (grid r c).Adj v w from by simpa [gridEdges] using h).ne

private theorem fits_pattern {T : Finset (Edge r c)} (hT : T ⊆ gridEdges r c)
    (v a b : Cell r c) :
    fits T (pattern v a b).1 (pattern v a b).2 ↔
      ∀ w, (edgeGraph T).Adj v w ↔ w = a ∨ w = b := by
  constructor
  · rintro ⟨hr, hd⟩ w
    rw [edge_adj_iff hT]
    constructor
    · intro hw
      by_contra! hab
      have hg : (grid r c).Adj v w := by
        simpa [gridEdges] using hT hw
      have hf : s(v, w) ∈ (pattern v a b).2 := by
        simpa [pattern] using (List.mem_map.mpr
          ⟨w, by simpa using And.intro hg hab, rfl⟩ :
          s(v, w) ∈ ((Finset.univ.filter fun u => (grid r c).Adj v u ∧ u ≠ a ∧ u ≠ b).toList.map
            fun u => s(v, u)))
      exact hd _ hf hw
    · rintro (rfl | rfl)
      · exact hr _ (by simp [pattern])
      · exact hr _ (by simp [pattern])
  · intro h
    constructor
    · intro e he
      simp only [pattern, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (edge_adj_iff hT v a).mp ((h a).mpr (Or.inl rfl))
      · exact (edge_adj_iff hT v b).mp ((h b).mpr (Or.inr rfl))
    · intro e he hm
      change e ∈ List.map _ _ at he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he
      have hn : (grid r c).Adj v w ∧ w ≠ a ∧ w ≠ b := by simpa using hw
      exact ((h w).mp ((edge_adj_iff hT v w).mpr hm)).elim hn.2.1 hn.2.2

private theorem good_patterns (r c : ℕ) :
    ((trees r c).filter fun T => avoids T (patterns r c)) = corridorFreeTrees r c := by
  ext T
  simp only [corridorFreeTrees, Finset.mem_filter]
  refine and_congr_right fun hT => ?_
  have hPattern : (∃ p ∈ patterns r c, fits T p.1 p.2) ↔ hasCorridor T := by
    simp only [hasCorridor, patterns, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, ⟨⟨v, a, b⟩, hop, rfl⟩, hf⟩
      exact ⟨v, a, b, hop, (fits_pattern (tree_subset hT) v a b).mp hf⟩
    · rintro ⟨v, a, b, hop, hf⟩
      exact ⟨pattern v a b, ⟨(v, a, b), hop, rfl⟩, (fits_pattern (tree_subset hT) v a b).mpr hf⟩
  constructor
  · intro hAvoid hHas
    obtain ⟨p, hp, hf⟩ := hPattern.mpr hHas
    exact hAvoid p hp hf
  · intro hNo p hp hf
    exact hNo (hPattern.mp ⟨p, hp, hf⟩)

private theorem corridor_count (r c : ℕ) (required deleted : List (Edge r c)) :
    corridorCount r c required deleted =
      ((family (corridorFreeTrees r c) required deleted).card : ℤ) := by
  rw [corridorCount, avoid_count _ _ (ordinary_count r c), good_patterns]

end Grid

section Sampling

variable {E : Type*} [DecidableEq E]

private noncomputable def rankDecode (F : Finset (Finset E)) :=
  decode (fun required deleted => (family F required deleted).card)

private theorem decode_spec (F : Finset (Finset E)) (edges : List E)
    (required deleted : List E)
    (hs : ∀ T ∈ family F required deleted, ∀ e ∈ T, e ∈ required ∨ e ∈ edges) :
    (∀ i < (family F required deleted).card,
      rankDecode F edges required deleted i ∈ family F required deleted) ∧
    Set.InjOn (rankDecode F edges required deleted) {i | i < (family F required deleted).card} := by
  induction edges generalizing required deleted with
  | nil =>
    have hEq : ∀ T ∈ family F required deleted, T = required.toFinset := by
      intro T hT
      ext e
      rw [List.mem_toFinset]
      exact ⟨fun he => (hs T hT e he).resolve_right List.not_mem_nil,
        (Finset.mem_filter.mp hT).2.1 e⟩
    have hcard : (family F required deleted).card ≤ 1 := by
      simpa using Finset.card_le_card (show family F required deleted ⊆ {required.toFinset} from
        fun T hT => Finset.mem_singleton.mpr (hEq T hT))
    constructor
    · intro i hi
      obtain ⟨T, hT⟩ := Finset.card_pos.mp (by omega : 0 < (family F required deleted).card)
      simpa [rankDecode, decode, hEq T hT] using hT
    · intro i hi j hj _
      change i < (family F required deleted).card at hi
      change j < (family F required deleted).card at hj
      omega
  | cons e es ih =>
    let C := family F required deleted
    let L := family F required (e :: deleted)
    let R := family F (e :: required) deleted
    have hL : L = C.filter (fun T => e ∉ T) := family_omit F required deleted e
    have hR : R = C.filter (fun T => e ∈ T) := family_include F required deleted e
    have hcard : R.card + L.card = C.card := by
      rw [hR, hL]
      exact Finset.card_filter_add_card_filter_not (s := C) (fun T => e ∈ T)
    have hleft (T) (hT : T ∈ L) : T ∈ C ∧ e ∉ T :=
      Finset.mem_filter.mp (hL ▸ hT)
    have hright (T) (hT : T ∈ R) : T ∈ C ∧ e ∈ T :=
      Finset.mem_filter.mp (hR ▸ hT)
    have hsL : ∀ T ∈ L, ∀ x ∈ T, x ∈ required ∨ x ∈ es := by
      intro T hT x hx
      rcases hs T (hleft T hT).1 x hx with hr | hl
      · exact Or.inl hr
      · rcases List.mem_cons.mp hl with rfl | he
        · exact ((hleft T hT).2 hx).elim
        · exact Or.inr he
    have hsR : ∀ T ∈ R, ∀ x ∈ T, x ∈ e :: required ∨ x ∈ es := by
      intro T hT x hx
      specialize hs T (hright T hT).1 x hx
      simp only [List.mem_cons] at hs ⊢
      tauto
    obtain ⟨memL, injL⟩ := ih required (e :: deleted) hsL
    obtain ⟨memR, injR⟩ := ih (e :: required) deleted hsR
    change ∀ i < R.card, rankDecode F es (e :: required) deleted i ∈ R at memR
    have decodeL (i : ℕ) (hi : i < L.card) :
        rankDecode F (e :: es) required deleted i =
          rankDecode F es required (e :: deleted) i := by
      have h : i < (family F required (e :: deleted)).card := hi
      simp only [rankDecode, decode, if_pos h]
    have decodeR (i : ℕ) (hi : ¬i < L.card) :
        rankDecode F (e :: es) required deleted i =
          rankDecode F es (e :: required) deleted (i - L.card) := by
      have h : ¬i < (family F required (e :: deleted)).card := hi
      simp only [rankDecode, decode, if_neg h, L]
    constructor
    · intro i hi
      change i < C.card at hi
      by_cases hiL : i < L.card
      · rw [decodeL i hiL]
        exact (hleft _ (memL i hiL)).1
      · rw [decodeR i hiL]
        exact (hright _ (memR (i - L.card) (by omega))).1
    · intro i hi j hj hij
      change i < C.card at hi
      change j < C.card at hj
      by_cases hiL : i < L.card
      · rw [decodeL i hiL] at hij
        by_cases hjL : j < L.card
        · rw [decodeL j hjL] at hij
          exact injL hiL hjL hij
        · rw [decodeR j hjL] at hij
          exact ((hleft _ (memL i hiL)).2 (hij ▸ (hright _ (memR (j - L.card) (by omega))).2)).elim
      · rw [decodeR i hiL] at hij
        by_cases hjL : j < L.card
        · rw [decodeL j hjL] at hij
          exact ((hleft _ (memL j hjL)).2 (hij ▸ (hright _ (memR (i - L.card) (by omega))).2)).elim
        · rw [decodeR j hjL] at hij
          have hsub : i - L.card = j - L.card := injR
            (show i - L.card < R.card by omega) (show j - L.card < R.card by omega) hij
          omega

end Sampling

end OMA.P_mo_186126

open OMA.S_mo_186126 OMA.S_mo_186126.CorridorCount OMA.S_mo_186126.CorridorGrid
  OMA.S_mo_186126.CorridorSampling OMA.P_mo_186126
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_186126.main := by
  intro r c
  refine ⟨corridor_count r c, ?_⟩
  let F := corridorFreeTrees r c
  let es := (gridEdges r c).toList
  have hF : family F [] [] = F := by simp [family, fits]
  have hs : ∀ T ∈ family F [] ([] : List (Edge r c)), ∀ e ∈ T, e ∈ [] ∨ e ∈ es := by
    rw [hF]
    intro T hT e he
    exact Or.inr (Finset.mem_toList.mpr (tree_subset (Finset.mem_filter.mp hT).1 he))
  obtain ⟨hm, hi⟩ := decode_spec F es [] [] hs
  rw [hF] at hm hi
  let f : Fin F.card → ↥F := fun i => ⟨rankDecode F es [] [] i.val, hm i.val i.isLt⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (hi i.isLt j.isLt (congrArg Subtype.val hij))
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp⟩
  refine ⟨Equiv.ofBijective f hbij, fun i => ?_⟩
  change rankDecode F es [] [] i.val =
    decode (fun required deleted => (corridorCount r c required deleted).toNat) es [] [] i.val
  have hways : (fun required deleted => (corridorCount r c required deleted).toNat) =
      (fun required deleted => (family F required deleted).card) := by
    funext required deleted
    rw [corridor_count]
    simp [F]
  rw [hways]
  rfl
