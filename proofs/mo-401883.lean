import OMAStatements.S_mo_401883
import Mathlib

/-!
The counterexample follows KP Hart's countable-cylinder construction.
https://mathoverflow.net/a/484995

We realize the compact extremally disconnected space using ultrafilters that
contain every dense open set. The resulting clopen sets retain the refinement
property of countable-coordinate cylinders.
-/

namespace OMA.P_mo_401883

open Set Filter Topology TopologicalSpace

noncomputable section

section CompactCover

variable {X : Type*} [TopologicalSpace X]

/-- The ultrafilters that contain every dense open set. -/
private def generic (X : Type*) [TopologicalSpace X] : Set (Ultrafilter X) :=
  ⋂ U : Opens X, ⋂ (_ : Dense (U : Set X)), {u | (U : Set X) ∈ u}

private theorem isClosed_generic : IsClosed (generic X) :=
  isClosed_iInter fun U => isClosed_iInter fun _ => ultrafilter_isClosed_basic (U : Set X)

private theorem mem_generic {u : Ultrafilter X} :
    u ∈ generic X ↔ ∀ U : Opens X, Dense (U : Set X) → (U : Set X) ∈ u := by
  simp [generic]

private theorem exists_generic {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ u ∈ generic X, U ∈ (u : Ultrafilter X) := by
  classical
  let S : Set (Set X) := {V | IsOpen V ∧ Dense V}
  have finite_dense : ∀ T : Finset (Set X), (T : Set (Set X)) ⊆ S →
      IsOpen (⋂₀ (T : Set (Set X))) ∧ Dense (⋂₀ (T : Set (Set X))) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [dense_univ]
    | @insert V T hVT ih =>
      intro hs
      have hV : V ∈ S := hs (by simp)
      have hT : (T : Set (Set X)) ⊆ S := fun W hW => hs (by simp [hW])
      obtain ⟨hTo, hTd⟩ := ih hT
      rw [Finset.coe_insert, sInter_insert]
      exact ⟨hV.1.inter hTo, hV.2.inter_of_isOpen_left hTd hV.1⟩
  obtain ⟨u, hu⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (insert U S)
    (fun T hT => by
      obtain ⟨_, hd⟩ := finite_dense (T.erase U) (by
        intro V hV
        have h := Finset.mem_erase.mp hV
        exact (mem_insert_iff.mp (hT h.2)).resolve_left h.1)
      obtain ⟨x, hxU, hx⟩ := hd.inter_open_nonempty U ho hne
      refine ⟨x, mem_sInter.mpr fun V hV => ?_⟩
      by_cases he : V = U
      · exact he ▸ hxU
      · exact mem_sInter.mp hx V (Finset.mem_erase.mpr ⟨he, hV⟩))
  exact ⟨u, mem_generic.mpr fun V hV => hu (mem_insert_of_mem _ ⟨V.isOpen, hV⟩),
    hu (mem_insert _ _)⟩

private def encode (u : Ultrafilter X) (U : Opens X) : Bool := by
  classical
  exact decide ((U : Set X) ∈ u)

private theorem encode_true {u : Ultrafilter X} {U : Opens X} :
    encode u U = true ↔ (U : Set X) ∈ u := by
  classical
  simp [encode]

private theorem continuous_encode : Continuous (encode (X := X)) := by
  apply continuous_pi
  intro U
  apply continuous_def.mpr
  intro V _
  have h₁ : (fun u : Ultrafilter X => encode u U) ⁻¹' {true} = {u | (U : Set X) ∈ u} := by
    ext u
    exact encode_true
  have h₀ : (fun u : Ultrafilter X => encode u U) ⁻¹' {false} =
      ({u : Ultrafilter X | (U : Set X) ∈ u})ᶜ := by
    rw [← h₁, ← preimage_compl]
    congr 1
    ext b
    cases b <;> simp
  rw [← biUnion_of_singleton V, preimage_iUnion₂]
  apply isOpen_biUnion
  intro b _
  cases b with
  | false => rw [h₀]; exact (ultrafilter_isClosed_basic _).isOpen_compl
  | true => rw [h₁]; exact ultrafilter_isOpen_basic _

/-- The compact space of decisions on open sets made by generic ultrafilters. -/
private def Cover (X : Type*) [TopologicalSpace X] := encode '' generic X

private instance : TopologicalSpace (Cover X) :=
  inferInstanceAs (TopologicalSpace (↥(encode '' generic X)))

private instance : CompactSpace (Cover X) :=
  isCompact_iff_compactSpace.mp (isClosed_generic.isCompact.image continuous_encode)

private instance : T2Space (Cover X) :=
  inferInstanceAs (T2Space (↥(encode '' generic X)))

private def liftOpen (U : Opens X) : Set (Cover X) := {k | k.val U = true}

private theorem isClopen_liftOpen (U : Opens X) : IsClopen (liftOpen U) := by
  have hc : Continuous (fun k : Cover X => k.val U) :=
    (continuous_apply U).comp continuous_subtype_val
  exact ⟨isClosed_singleton.preimage hc, (isOpen_discrete {true}).preimage hc⟩

private theorem liftOpen_mono {U V : Opens X} (h : U ≤ V) : liftOpen U ⊆ liftOpen V := by
  rintro ⟨_, u, _, rfl⟩ hu
  exact encode_true.mpr (mem_of_superset (encode_true.mp hu) h)

private theorem liftOpen_nonempty {U : Opens X} :
    (liftOpen U).Nonempty ↔ (U : Set X).Nonempty := by
  constructor
  · rintro ⟨⟨_, u, _, rfl⟩, hu⟩
    exact Filter.nonempty_of_mem ((encode_true (u := u)).mp hu)
  · intro hU
    obtain ⟨u, hg, hu⟩ := exists_generic U.isOpen hU
    exact ⟨⟨encode u, u, hg, rfl⟩, encode_true.mpr hu⟩

private theorem liftOpen_inf (U V : Opens X) :
    liftOpen (U ⊓ V) = liftOpen U ∩ liftOpen V := by
  ext k
  rcases k with ⟨_, u, _, rfl⟩
  exact encode_true.trans ((Filter.inter_mem_iff).trans (and_congr encode_true.symm encode_true.symm))

private def openCompl (U : Opens X) : Opens X :=
  ⟨interior ((U : Set X)ᶜ), isOpen_interior⟩

private theorem liftOpen_compl (U : Opens X) :
    liftOpen (openCompl U) = (liftOpen U)ᶜ := by
  ext k
  rcases k with ⟨_, u, hg, rfl⟩
  change encode u (openCompl U) = true ↔ ¬ encode u U = true
  rw [encode_true, encode_true]
  have hd : Dense (↑(U ⊔ openCompl U) : Set X) := by
    intro x
    change x ∈ closure ((U : Set X) ∪ interior (U : Set X)ᶜ)
    rw [interior_compl, closure_union]
    by_cases hx : x ∈ closure (U : Set X)
    · exact Or.inl hx
    · exact Or.inr (subset_closure (show x ∈ (closure (U : Set X))ᶜ from hx))
  have hu := mem_generic.mp hg (U ⊔ openCompl U) hd
  change (U : Set X) ∪ (openCompl U : Set X) ∈ u at hu
  constructor
  · intro hC hU
    have hnot : (U : Set X)ᶜ ∈ u := mem_of_superset hC interior_subset
    exact (Ultrafilter.compl_mem_iff_notMem.mp hnot) hU
  · intro hU
    exact (Ultrafilter.union_mem_iff.mp hu).resolve_left hU

private theorem exists_liftOpen_of_mem {W : Set (Cover X)} (hW : IsOpen W) {k : Cover X}
    (hk : k ∈ W) : ∃ U : Opens X, k ∈ liftOpen U ∧ liftOpen U ⊆ W := by
  classical
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hW
  obtain ⟨I, s, hs, hV⟩ := isOpen_pi_iff.mp hVo k.val hk
  let C (U : Opens X) := if k.val U = true then U else openCompl U
  have coord (U : Opens X) (l : Cover X) :
      l ∈ liftOpen (C U) ↔ l.val U = k.val U := by
    cases hkU : k.val U
    · simp only [C, hkU, Bool.false_eq_true, ↓reduceIte, liftOpen_compl, mem_compl_iff]
      change (¬ l.val U = true) ↔ l.val U = false
      cases l.val U <;> simp
    · simp [C, hkU, liftOpen]
  have finite_cylinder (J : Finset (Opens X)) :
      ∃ U : Opens X, ∀ l : Cover X, l ∈ liftOpen U ↔ ∀ A ∈ J, l.val A = k.val A := by
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨⊤, ?_⟩
      rintro ⟨_, u, _, rfl⟩
      change encode u ⊤ = true ↔ _
      rw [encode_true]
      exact iff_of_true Filter.univ_mem (by simp)
    | @insert A J _ ih =>
      obtain ⟨U, hU⟩ := ih
      exact ⟨C A ⊓ U, fun l => by simp [liftOpen_inf, hU, coord]⟩
  obtain ⟨U, hU⟩ := finite_cylinder I
  refine ⟨U, (hU k).mpr (fun _ _ => rfl), fun l hl => hV ?_⟩
  exact fun A hA => (hU l).mp hl A hA ▸ (hs A hA).2

private instance : ExtremallyDisconnected (Cover X) where
  open_closure W hW := by
    let A := {U : Opens X | liftOpen U ⊆ W}
    let Z : Opens X := ⟨⋃ U : A, (U.val : Set X), isOpen_iUnion fun U => U.val.isOpen⟩
    have heq : closure W = liftOpen Z := by
      apply Subset.antisymm
      · apply closure_minimal _ (isClopen_liftOpen Z).1
        intro k hk
        obtain ⟨U, hkU, hUW⟩ := exists_liftOpen_of_mem hW hk
        exact liftOpen_mono (subset_iUnion (fun V : A => (V.val : Set X)) ⟨U, hUW⟩) hkU
      · intro k hk
        refine mem_closure_iff.mpr fun V hVo hkV => ?_
        obtain ⟨U, hkU, hUV⟩ := exists_liftOpen_of_mem hVo hkV
        have hn : (↑(U ⊓ Z) : Set X).Nonempty :=
          liftOpen_nonempty.mp ⟨k, by rw [liftOpen_inf]; exact ⟨hkU, hk⟩⟩
        obtain ⟨x, hxU, hxZ⟩ := hn
        obtain ⟨T, hxT⟩ := mem_iUnion.mp hxZ
        obtain ⟨l, hl⟩ := (liftOpen_nonempty (U := U ⊓ T.val)).mpr ⟨x, hxU, hxT⟩
        rw [liftOpen_inf] at hl
        exact ⟨l, hUV hl.1, T.property hl.2⟩
    exact heq ▸ (isClopen_liftOpen Z).2

end CompactCover

section Cylinders

/-- A Boolean cube equipped with the topology of countable-coordinate cylinders. -/
private def Cube (I : Type*) := I → Bool

private structure Cylinder (I : Type*) where
  support : Set I
  countable_support : support.Countable
  center : Cube I

variable {I : Type*}

private def Cylinder.carrier (C : Cylinder I) : Set (Cube I) :=
  {p | ∀ i ∈ C.support, p i = C.center i}

private theorem Cylinder.center_mem (C : Cylinder I) : C.center ∈ C.carrier :=
  fun _ _ => rfl

private instance : TopologicalSpace (Cube I) :=
  generateFrom (range (Cylinder.carrier (I := I)))

private theorem Cylinder.isOpen (C : Cylinder I) : IsOpen C.carrier :=
  GenerateOpen.basic _ (mem_range_self C)

private def Cylinder.toOpen (C : Cylinder I) : Opens (Cube I) :=
  ⟨C.carrier, C.isOpen⟩

private theorem exists_cylinder {U : Set (Cube I)} (hU : IsOpen U) {p : Cube I}
    (hp : p ∈ U) : ∃ C : Cylinder I, p ∈ C.carrier ∧ C.carrier ⊆ U := by
  have hb : IsTopologicalBasis (range (Cylinder.carrier (I := I))) := by
    refine ⟨?_, ?_, rfl⟩
    · rintro _ ⟨C, rfl⟩ _ ⟨D, rfl⟩ x ⟨hxC, hxD⟩
      let E : Cylinder I := ⟨C.support ∪ D.support, C.countable_support.union D.countable_support, x⟩
      refine ⟨E.carrier, mem_range_self E, E.center_mem, ?_⟩
      intro y hy
      exact ⟨fun i hi => (hy i (Or.inl hi)).trans (hxC i hi),
        fun i hi => (hy i (Or.inr hi)).trans (hxD i hi)⟩
    · rw [sUnion_range, iUnion_eq_univ_iff]
      exact fun x => ⟨⟨∅, countable_empty, x⟩, fun _ _ => rfl⟩
  obtain ⟨_, ⟨C, rfl⟩, hC, hCU⟩ := hb.exists_subset_of_mem_open hp hU
  exact ⟨C, hC, hCU⟩

private theorem cylinder_chain (C : ℕ → Cylinder I) (hC : Antitone (fun n => (C n).carrier)) :
    ∃ D : Cylinder I, ∀ n, D.carrier ⊆ (C n).carrier := by
  -- In the ordinary compact product the same cylinders are closed.
  have hc (n : ℕ) : @IsClosed (I → Bool) inferInstance (C n).carrier := by
    have heq : (C n).carrier = ⋂ i : (C n).support,
        ((fun p : I → Bool => p i.val) ⁻¹' {(C n).center i.val}) := by
      ext p
      constructor
      · intro hp
        exact mem_iInter.mpr fun i => hp i.val i.property
      · intro hp i hi
        exact mem_iInter.mp hp ⟨i, hi⟩
    rw [heq]
    exact isClosed_iInter fun i => isClosed_singleton.preimage (continuous_apply i.val)
  have hne : (⋂ n, (C n).carrier).Nonempty := by
    apply @IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (I → Bool) inferInstance (fun n => (C n).carrier) (fun n => hC (Nat.le_succ n))
    · exact fun n => ⟨(C n).center, (C n).center_mem⟩
    · exact (hc 0).isCompact
    · exact hc
  obtain ⟨p, hp⟩ := hne
  let D : Cylinder I := ⟨⋃ n, (C n).support, countable_iUnion fun n => (C n).countable_support, p⟩
  exact ⟨D, fun n _ hx i hi =>
    (hx i (mem_iUnion.mpr ⟨n, hi⟩)).trans (mem_iInter.mp hp n i hi)⟩

private theorem bool_not_ne (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

private theorem exists_split_cylinder [Uncountable I] (C : Cylinder I) :
    ∃ D E : Cylinder I, D.carrier ⊆ C.carrier ∧ E.carrier ⊆ C.carrier ∧
      Disjoint D.carrier E.carrier := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, i ∉ C.support := by
    by_contra! h
    have heq : C.support = univ := eq_univ_of_forall h
    exact not_countable_univ (heq ▸ C.countable_support)
  let p : Cube I := Function.update C.center i (!(C.center i))
  let D : Cylinder I := ⟨insert i C.support, C.countable_support.insert i, C.center⟩
  let E : Cylinder I := ⟨insert i C.support, C.countable_support.insert i, p⟩
  refine ⟨D, E, ?_, ?_, ?_⟩
  · exact fun _ hy j hj => hy j (mem_insert_of_mem _ hj)
  · intro x hx j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    exact (hx j (mem_insert_of_mem _ hj)).trans (Function.update_of_ne hji _ _)
  · rw [Set.disjoint_left]
    intro x hx hy
    have heq : C.center i = p i :=
      (hx i (mem_insert _ _)).symm.trans (hy i (mem_insert _ _))
    have hp : p i = !(C.center i) :=
      Function.update_self i _ (fun j => C.center j)
    exact bool_not_ne _ (hp.symm.trans heq.symm)

private theorem nonempty_liftCylinder (C : Cylinder I) : (liftOpen C.toOpen).Nonempty :=
  liftOpen_nonempty.mpr ⟨C.center, C.center_mem⟩

private theorem no_isolated [Uncountable I] (k : Cover (Cube I)) :
    ¬ IsOpen ({k} : Set (Cover (Cube I))) := by
  intro h
  obtain ⟨U, hk, hU⟩ := exists_liftOpen_of_mem h (mem_singleton k)
  obtain ⟨p, hp⟩ := liftOpen_nonempty.mp ⟨k, hk⟩
  obtain ⟨C, _, hCU⟩ := exists_cylinder U.isOpen hp
  obtain ⟨D, E, hD, hE, hDE⟩ := exists_split_cylinder C
  obtain ⟨a, ha⟩ := nonempty_liftCylinder D
  obtain ⟨b, hb⟩ := nonempty_liftCylinder E
  have ha' : a = k := hU (liftOpen_mono (hD.trans hCU) ha)
  have hb' : b = k := hU (liftOpen_mono (hE.trans hCU) hb)
  have hab : (liftOpen (D.toOpen ⊓ E.toOpen)).Nonempty := by
    rw [liftOpen_inf]
    exact ⟨k, ha' ▸ ha, hb' ▸ hb⟩
  obtain ⟨x, hx, hx'⟩ := liftOpen_nonempty.mp hab
  exact Set.disjoint_left.mp hDE hx hx'

private theorem refine_cylinder {α : Type*} {f : Cover (Cube I) → (α → Bool)}
    (hf : Continuous f) (a : α) (C : Cylinder I) :
    ∃ D : Cylinder I, D.carrier ⊆ C.carrier ∧
      ∃ b : Bool, ∀ k ∈ liftOpen D.toOpen, f k a = b := by
  obtain ⟨k, hk⟩ := nonempty_liftCylinder C
  let V := liftOpen C.toOpen ∩ (fun x => f x a) ⁻¹' {f k a}
  have hv : IsOpen V :=
    (isClopen_liftOpen _).2.inter ((isOpen_discrete _).preimage ((continuous_apply a).comp hf))
  obtain ⟨U, hkU, hUV⟩ := exists_liftOpen_of_mem hv (show k ∈ V from ⟨hk, rfl⟩)
  have hn : (liftOpen (U ⊓ C.toOpen)).Nonempty := by
    rw [liftOpen_inf]
    exact ⟨k, hkU, hk⟩
  obtain ⟨p, hp⟩ := liftOpen_nonempty.mp hn
  obtain ⟨D, _, hDU⟩ := exists_cylinder (U ⊓ C.toOpen).isOpen hp
  refine ⟨D, fun x hx => (hDU hx).2, f k a, fun x hx => ?_⟩
  have hsub : D.toOpen ≤ U := fun y hy => (hDU hy).1
  exact (hUV (liftOpen_mono hsub hx)).2

private theorem not_quasiOpen {α : Type*} [Infinite α]
    {f : Cover (Cube I) → (α → Bool)} (hf : Continuous f) :
    ¬ OMA.S_mo_401883.QuasiOpen f := by
  classical
  let e := Infinite.natEmbedding α
  let base : Cylinder I := ⟨∅, countable_empty, fun _ => false⟩
  let next (n : ℕ) (C : Cylinder I) := (refine_cylinder hf (e n) C).choose
  have hnext (n : ℕ) (C : Cylinder I) : (next n C).carrier ⊆ C.carrier ∧
      ∃ b : Bool, ∀ k ∈ liftOpen (next n C).toOpen, f k (e n) = b :=
    (refine_cylinder hf (e n) C).choose_spec
  let C : ℕ → Cylinder I := Nat.rec base next
  have hC : Antitone (fun n => (C n).carrier) :=
    antitone_nat_of_succ_le fun n => (hnext n (C n)).1
  obtain ⟨D, hD⟩ := cylinder_chain C hC
  have hconstant (n : ℕ) : ∃ b : Bool, ∀ k ∈ liftOpen D.toOpen, f k (e n) = b := by
    obtain ⟨b, hb⟩ := (hnext n (C n)).2
    exact ⟨b, fun k hk => hb k (liftOpen_mono (hD (n + 1)) hk)⟩
  intro hq
  obtain ⟨z, hz⟩ := hq (liftOpen D.toOpen) (isClopen_liftOpen _).2 (nonempty_liftCylinder D)
  obtain ⟨J, U, hU, hsub⟩ := isOpen_pi_iff.mp isOpen_interior z hz
  obtain ⟨n, hn⟩ : ∃ n, e n ∉ J := by
    by_contra! h
    exact (infinite_range_of_injective e.injective).not_finite
      (J.finite_toSet.subset (range_subset_iff.mpr h))
  let z' := Function.update z (e n) (!(z (e n)))
  have hz' : z' ∈ interior (f '' liftOpen D.toOpen) :=
    hsub (fun i hi => by
      have hne : i ≠ e n := fun h => hn (h ▸ hi)
      simpa [z', Function.update_of_ne hne] using (hU i hi).2)
  obtain ⟨b, hb⟩ := hconstant n
  obtain ⟨k, hk, rfl⟩ := interior_subset hz
  obtain ⟨k', hk', hEq⟩ := interior_subset hz'
  have heq : z' (e n) = f k (e n) :=
    (congrFun hEq (e n)).symm.trans ((hb k' hk').trans (hb k hk).symm)
  simp only [z', Function.update_self] at heq
  exact bool_not_ne _ heq

end Cylinders

end

end OMA.P_mo_401883

open OMA.P_mo_401883 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401883.main) := by
  intro h
  obtain ⟨α, hα, f, hf, hqo⟩ := h (Cover (Cube (ULift ℝ))) (no_isolated (I := ULift ℝ))
  exact not_quasiOpen hf hqo
