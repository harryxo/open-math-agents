import OMAStatements.S_mo_443076
import Mathlib

open Set TopologicalSpace
open scoped Topology

namespace OMA.P_mo_443076

open OMA.S_mo_443076

variable {X : Type*} [TopologicalSpace X]

private theorem graphOpen_isOpen (τ : TopologicalSpace Bool) {W : Set (X × Bool)}
    (hW : let := τ; IsOpen W) : IsOpen[graphTopology X τ] (graphOpen W) :=
  isOpen_generateFrom_of_mem ⟨W, hW, rfl⟩

private theorem graph_le (τ : TopologicalSpace Bool) (t : TopologicalSpace (Set X))
    (h : let := τ; ∀ W : Set (X × Bool), IsOpen W → IsOpen[t] (graphOpen W)) :
    t ≤ graphTopology X τ := by
  let := τ
  apply le_generateFrom_iff_subset_isOpen.mpr
  rintro _ ⟨W, hW, rfl⟩
  exact h W hW

private theorem exists_graphOpen (τ : TopologicalSpace Bool) {S : Set (Set X)}
    (hS : IsOpen[graphTopology X τ] S) {A : Set X} (hA : A ∈ S) :
    let := τ
    ∃ W : Set (X × Bool), IsOpen W ∧ A ∈ graphOpen W ∧ graphOpen W ⊆ S := by
  let := τ
  let _ : TopologicalSpace (Set X) := graphTopology X τ
  let G : Set (Set (Set X)) := graphOpen '' {W : Set (X × Bool) | IsOpen W}
  have hUniv : univ ∈ G := by
    have hW : IsOpen (univ : Set (X × Bool)) := isOpen_univ
    exact ⟨univ, hW, by ext B; simp [graphOpen]⟩
  have hInter : ∀ ⦃s⦄, s ∈ G → ∀ ⦃t⦄, t ∈ G → s ∩ t ∈ G := by
    rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
    change IsOpen U at hU
    change IsOpen V at hV
    have hUV : IsOpen (U ∩ V) := hU.inter hV
    refine ⟨U ∩ V, hUV, ?_⟩
    ext B
    simp only [graphOpen, mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro h
      exact ⟨⟨fun x hx => (h.1 x hx).1, fun x hx => (h.2 x hx).1⟩,
        ⟨fun x hx => (h.1 x hx).2, fun x hx => (h.2 x hx).2⟩⟩
    · rintro ⟨hU, hV⟩
      exact ⟨fun x hx => ⟨hU.1 x hx, hV.1 x hx⟩,
        fun x hx => ⟨hU.2 x hx, hV.2 x hx⟩⟩
  have hb : @IsTopologicalBasis _ (graphTopology X τ) (insert univ G) :=
    isTopologicalBasis_of_subbasis_of_inter rfl hInter
  rw [insert_eq_of_mem hUniv] at hb
  obtain ⟨_, ⟨W, hW, rfl⟩, hAW, hWS⟩ := hb.isOpen_iff.mp hS A hA
  exact ⟨W, hW, hAW, hWS⟩

/-- The discrete target permits independent open slices at the two labels. -/
private theorem discrete_band {L U : Set X} (hL : IsClosed L) (hU : IsOpen U) :
    IsOpen[graphTopology X ⊥] {A | L ⊆ A ∧ A ⊆ U} := by
  let _ : TopologicalSpace Bool := ⊥
  let W : Set (X × Bool) := (Lᶜ ×ˢ {false}) ∪ (U ×ˢ {true})
  have hf : IsOpen ({false} : Set Bool) := trivial
  have ht : IsOpen ({true} : Set Bool) := trivial
  have hW : IsOpen W := (hL.isOpen_compl.prod hf).union (hU.prod ht)
  have heq : graphOpen W = {A | L ⊆ A ∧ A ⊆ U} := by
    have htSlice (x : X) : (x, true) ∈ W ↔ x ∈ U := by simp [W]
    have hfSlice (x : X) : (x, false) ∈ W ↔ x ∉ L := by simp [W]
    ext A
    constructor
    · intro h
      refine ⟨?_, fun x hx => (htSlice x).mp (h.1 x hx)⟩
      intro x hx
      by_contra hn
      exact (hfSlice x).mp (h.2 x hn) hx
    · intro h
      exact ⟨fun x hx => (htSlice x).mpr (h.2 hx),
        fun x hx => (hfSlice x).mpr fun hLx => hx (h.1 hLx)⟩
  exact heq ▸ graphOpen_isOpen ⊥ hW

/-- For the Sierpiński target a closed lower bound on the subset gives a graph open set. -/
private theorem sierpinski_cone {L : Set X} (hL : IsClosed L) :
    IsOpen[graphTopology X sierpinski] {A | L ⊆ A} := by
  let _ : TopologicalSpace Bool := sierpinski
  let W : Set (X × Bool) := (Lᶜ ×ˢ univ) ∪ (univ ×ˢ {true})
  have ht : IsOpen ({true} : Set Bool) := by
    change false ∈ ({true} : Set Bool) → true ∈ ({true} : Set Bool)
    simp
  have hW : IsOpen W := (hL.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod ht)
  have heq : graphOpen W = {A | L ⊆ A} := by
    have htSlice (x : X) : (x, true) ∈ W := by simp [W]
    have hfSlice (x : X) : (x, false) ∈ W ↔ x ∉ L := by simp [W]
    ext A
    constructor
    · intro h x hx
      by_contra hn
      exact (hfSlice x).mp (h.2 x hn) hx
    · intro h
      exact ⟨fun x _ => htSlice x, fun x hx => (hfSlice x).mpr fun hLx => hx (h hLx)⟩
  exact heq ▸ graphOpen_isOpen sierpinski hW

private theorem discrete_le_vietoris :
    graphTopology X ⊥ ≤ TopologicalSpace.vietoris X ↔ T1Space X := by
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    let S : Set (Set X) := {A | (A ∩ (univ : Set X)).Nonempty}
    have hS : IsOpen[graphTopology X ⊥] S :=
      h S (vietoris.isOpen_inter_nonempty_of_isOpen isOpen_univ)
    have hx : ({x} : Set X) ∈ S := ⟨x, mem_singleton _, mem_univ _⟩
    obtain ⟨W, hW, hWx, hWS⟩ := exists_graphOpen ⊥ hS hx
    let _ : TopologicalSpace Bool := ⊥
    have hopen : IsOpen {y : X | (y, false) ∈ W} :=
      hW.preimage (continuous_id.prodMk continuous_const)
    have hn : (x, false) ∉ W := by
      intro hf
      have hEmpty : (∅ : Set X) ∈ graphOpen W := by
        refine ⟨fun y hy => hy.elim, fun y _ => ?_⟩
        rcases eq_or_ne y x with rfl | hy
        · exact hf
        · exact hWx.2 y (by simpa using hy)
      obtain ⟨y, hy, _⟩ := hWS hEmpty
      exact hy.elim
    have heq : {y : X | (y, false) ∈ W} = ({x} : Set X)ᶜ := by
      ext y
      rcases eq_or_ne y x with rfl | hy
      · simp [hn]
      · have hyW := hWx.2 y (by simpa using hy)
        simp [hy, hyW]
    exact ⟨heq ▸ hopen⟩
  · intro h
    let := h
    apply le_generateFrom_iff_subset_isOpen.mpr
    rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
    · change IsOpen[graphTopology X ⊥] {A | A ⊆ U}
      simpa only [empty_subset, true_and] using discrete_band (L := ∅) isClosed_empty hU
    · change IsOpen[graphTopology X ⊥] {A | (A ∩ U).Nonempty}
      have heq : {A : Set X | (A ∩ U).Nonempty} =
          ⋃ x ∈ U, {A | ({x} : Set X) ⊆ A ∧ A ⊆ univ} := by
        ext A
        simp only [mem_ofPred_eq, mem_iUnion, singleton_subset_iff, subset_univ, and_true]
        exact ⟨fun ⟨x, hxA, hxU⟩ => ⟨x, hxU, hxA⟩,
          fun ⟨x, hxU, hxA⟩ => ⟨x, hxA, hxU⟩⟩
      rw [heq]
      let _ : TopologicalSpace (Set X) := graphTopology X ⊥
      exact isOpen_iUnion fun x => isOpen_iUnion fun _ =>
        discrete_band isClosed_singleton isOpen_univ

/-- The full subset is isolated in the Vietoris topology precisely on finite discrete spaces. -/
private theorem finite_discrete_of_open_univ
    (h : IsOpen[TopologicalSpace.vietoris X] ({(univ : Set X)} : Set (Set X))) :
    Finite X ∧ DiscreteTopology X := by
  classical
  let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  obtain ⟨_, ⟨family, ⟨hfinite, hopen⟩, rfl⟩, hmem, hsub⟩ :=
    (vietoris.isTopologicalBasis (α := X)).isOpen_iff.mp h univ (mem_singleton _)
  have hsingle : ∀ x : X, ({x} : Set X) ∈ family := by
    intro x
    by_contra hx
    have hdel : ((univ : Set X) \ {x}) ∈
        {A ⊆ ⋃₀ family | ∀ U ∈ family, (A ∩ U).Nonempty} := by
      refine ⟨fun y hy => hmem.1 hy.1, fun U hU => ?_⟩
      have hne : (U \ {x}).Nonempty := by
        by_contra hn
        have hUx : U ⊆ {x} := sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hn)
        obtain ⟨y, _, hyU⟩ := hmem.2 U hU
        have hyx : y = x := by simpa using hUx hyU
        have heq : U = {x} := Subset.antisymm hUx (singleton_subset_iff.mpr (hyx ▸ hyU))
        exact hx (heq ▸ hU)
      obtain ⟨y, hyU, hyx⟩ := hne
      exact ⟨y, ⟨mem_univ _, hyx⟩, hyU⟩
    have heq : ((univ : Set X) \ {x}) = univ := mem_singleton_iff.mp (hsub hdel)
    have hxdel : x ∈ ((univ : Set X) \ {x}) := heq.symm ▸ mem_univ x
    exact hxdel.2 (mem_singleton _)
  let _ : Finite family := hfinite
  refine ⟨Finite.of_injective (fun x => (⟨{x}, hsingle x⟩ : family)) ?_,
    discreteTopology_iff_isOpen_singleton.mpr fun x => hopen _ (hsingle x)⟩
  intro x y hxy
  exact singleton_eq_singleton_iff.mp (congrArg Subtype.val hxy)

private theorem vietoris_discrete [Finite X] [DiscreteTopology X] :
    TopologicalSpace.vietoris X = ⊥ := by
  apply eq_bot_of_singletons_open
  intro A
  have heq : ({A} : Set (Set X)) =
      A.powerset ∩ ⋂ x ∈ A, {B | (B ∩ ({x} : Set X)).Nonempty} := by
    ext B
    simp only [mem_singleton_iff, mem_inter_iff, mem_powerset_iff, mem_iInter, mem_ofPred_eq,
      inter_singleton_nonempty]
    exact ⟨fun h => h ▸ ⟨Subset.rfl, fun _ hx => hx⟩,
      fun ⟨hBA, hAB⟩ => Subset.antisymm hBA hAB⟩
  rw [heq]
  let := TopologicalSpace.vietoris X
  exact (isOpen_discrete A).powerset_vietoris.inter <|
    (toFinite A).isOpen_biInter fun x _ =>
      vietoris.isOpen_inter_nonempty_of_isOpen (isOpen_discrete ({x} : Set X))

private theorem vietoris_le_of_univ (τ : TopologicalSpace Bool)
    (h : IsOpen[graphTopology X τ] ({(univ : Set X)} : Set (Set X))) :
    TopologicalSpace.vietoris X ≤ graphTopology X τ ↔ Finite X ∧ DiscreteTopology X := by
  constructor
  · intro hle
    exact finite_discrete_of_open_univ (hle _ h)
  · rintro ⟨hf, hd⟩
    let := hf
    let := hd
    rw [vietoris_discrete]
    exact bot_le

private theorem empty_graph_le (τ : TopologicalSpace Bool) (h : IsEmpty X) :
    graphTopology X τ ≤ TopologicalSpace.vietoris X := by
  let := h
  let _ : Subsingleton (Set X) := ⟨fun A B => Set.ext fun x => isEmptyElim x⟩
  exact le_of_eq (Subsingleton.elim _ _)

private theorem sierpinski_le_vietoris :
    graphTopology X sierpinski ≤ TopologicalSpace.vietoris X ↔ IsEmpty X := by
  refine ⟨fun h => ⟨fun x => ?_⟩, empty_graph_le sierpinski⟩
  have hOpen : IsOpen[graphTopology X sierpinski] ({(∅ : Set X)} : Set (Set X)) :=
    h _ vietoris.isClopen_singleton_empty.2
  obtain ⟨W, hW, hEmpty, hsub⟩ := exists_graphOpen sierpinski hOpen (mem_singleton _)
  let _ : TopologicalSpace Bool := sierpinski
  have hfalse (y : X) : (y, false) ∈ W := hEmpty.2 y (notMem_empty _)
  have htrue : (x, true) ∈ W := by
    have hs : IsOpen {b : Bool | (x, b) ∈ W} :=
      hW.preimage (continuous_const.prodMk continuous_id)
    exact hs (hfalse x)
  have hsing : ({x} : Set X) ∈ graphOpen W := by
    refine ⟨fun y hy => ?_, fun y _ => hfalse y⟩
    rw [mem_singleton_iff.mp hy]
    exact htrue
  have heq : ({x} : Set X) = ∅ := mem_singleton_iff.mp (hsub hsing)
  exact notMem_empty _ (heq ▸ mem_singleton x)

private theorem graph_indiscrete : graphTopology X ⊤ = ⊤ := by
  refine top_unique (graph_le ⊤ ⊤ fun W hW => ?_)
  let _ : TopologicalSpace Bool := ⊤
  have hs (x : X) : IsOpen {b : Bool | (x, b) ∈ W} :=
    hW.preimage (continuous_const.prodMk continuous_id)
  have heq (x : X) : (x, true) ∈ W ↔ (x, false) ∈ W := by
    rcases (TopologicalSpace.isOpen_top_iff _).mp (hs x) with h | h
    · change true ∈ {b : Bool | (x, b) ∈ W} ↔ false ∈ {b : Bool | (x, b) ∈ W}
      simp [h]
    · change true ∈ {b : Bool | (x, b) ∈ W} ↔ false ∈ {b : Bool | (x, b) ∈ W}
      simp [h]
  have hconst (A : Set X) : A ∈ graphOpen W ↔ ∀ x : X, (x, false) ∈ W := by
    classical
    refine ⟨fun h x => ?_, fun h => ⟨fun x _ => (heq x).mpr (h x), fun x _ => h x⟩⟩
    by_cases hx : x ∈ A
    · exact (heq x).mp (h.1 x hx)
    · exact h.2 x hx
  apply (TopologicalSpace.isOpen_top_iff _).mpr
  by_cases h : ∀ x : X, (x, false) ∈ W
  · exact Or.inr (eq_univ_of_forall fun A => (hconst A).mpr h)
  · exact Or.inl (eq_empty_iff_forall_notMem.mpr fun A ha => h ((hconst A).mp ha))

private theorem indiscrete_le_vietoris :
    graphTopology X ⊤ ≤ TopologicalSpace.vietoris X ↔ IsEmpty X := by
  refine ⟨fun h => ⟨fun x => ?_⟩, empty_graph_le ⊤⟩
  have hopen : IsOpen[⊤] ({(∅ : Set X)} : Set (Set X)) :=
    graph_indiscrete (X := X) ▸ h _ vietoris.isClopen_singleton_empty.2
  rcases (TopologicalSpace.isOpen_top_iff _).mp hopen with h0 | h1
  · exact notMem_empty _ (h0 ▸ mem_singleton (∅ : Set X))
  · have hmem : ({x} : Set X) ∈ ({(∅ : Set X)} : Set (Set X)) := h1.symm ▸ mem_univ _
    exact notMem_empty _ ((mem_singleton_iff.mp hmem) ▸ mem_singleton x)

end OMA.P_mo_443076

open OMA.P_mo_443076 OMA.S_mo_443076

theorem OMA.solution : type_of% @OMA.S_mo_443076.main := by
  intro X _
  apply And.intro discrete_le_vietoris
  have hd : IsOpen[graphTopology X ⊥] ({(Set.univ : Set X)} : Set (Set X)) := by
    change IsOpen[graphTopology X ⊥] {A : Set X | A = Set.univ}
    simpa only [Set.subset_univ, and_true, Set.univ_subset_iff] using
      discrete_band (L := (Set.univ : Set X)) isClosed_univ isOpen_univ
  have hs : IsOpen[graphTopology X sierpinski] ({(Set.univ : Set X)} : Set (Set X)) := by
    change IsOpen[graphTopology X sierpinski] {A : Set X | A = Set.univ}
    simpa only [Set.univ_subset_iff] using
      sierpinski_cone (L := (Set.univ : Set X)) isClosed_univ
  exact ⟨vietoris_le_of_univ ⊥ hd, sierpinski_le_vietoris, vietoris_le_of_univ sierpinski hs,
    indiscrete_le_vietoris, graph_indiscrete (X := X) ▸ le_top⟩
