import OMAStatements.S_mo_177927
import Mathlib

namespace OMA.P_mo_177927

open OMA.S_mo_177927

noncomputable section

variable {n : ℕ}

private theorem preserves_adj {f : Equiv.Perm (Vertex n)}
    (hf : f ∈ automorphisms n) (x y : Vertex n) :
    (subdivision n).Adj (f x) (f y) ↔ (subdivision n).Adj x y :=
  hf x y

private theorem lift_mem (p : Equiv.Perm (Fin n)) : lift p ∈ automorphisms n := by
  intro x y
  cases x <;> cases y <;> simp [lift, edgePerm, subdivision]

private theorem lift_one : lift (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x
  cases x with
  | inl i => rfl
  | inr e =>
    change Sum.inr (edgePerm 1 e) = Sum.inr e
    apply congrArg Sum.inr
    apply Subtype.ext
    change e.val.map (Function.Embedding.refl _) = e.val
    exact Finset.map_refl

private theorem lift_mul (p q : Equiv.Perm (Fin n)) : lift (p * q) = lift p * lift q := by
  ext x
  cases x with
  | inl i => rfl
  | inr e =>
    change Sum.inr (edgePerm (p * q) e) = Sum.inr (edgePerm p (edgePerm q e))
    apply congrArg Sum.inr
    apply Subtype.ext
    change e.val.map (p * q).toEmbedding = (e.val.map q.toEmbedding).map p.toEmbedding
    rw [Finset.map_map] <;> rfl

private theorem lift_injective : Function.Injective (lift (n := n)) := by
  intro p q hpq
  apply Equiv.ext
  intro i
  have h : (Sum.inl (p i) : Vertex n) = Sum.inl (q i) :=
    congrArg (fun f : Equiv.Perm (Vertex n) => f (Sum.inl i)) hpq
  exact Sum.inl.inj h

private def leftNeighbors (i : Fin n) :
    {j : Fin n // j ≠ i} ≃ (subdivision n).neighborSet (Sum.inl i) := by
  let mkEdge (j : {j : Fin n // j ≠ i}) : Edge n :=
    ⟨{i, j.val}, Finset.card_eq_two.mpr ⟨i, j.val, Ne.symm j.prop, rfl⟩⟩
  refine Equiv.ofBijective (fun j => ⟨Sum.inr (mkEdge j), by
    change i ∈ (mkEdge j).val
    simp [mkEdge]⟩) ⟨?_, ?_⟩
  · intro j k hjk
    have he : (mkEdge j).val = (mkEdge k).val :=
      congrArg Subtype.val (Sum.inr.inj (congrArg Subtype.val hjk))
    have hj : j.val ∈ (mkEdge k).val := by rw [← he]; simp [mkEdge]
    apply Subtype.ext
    simpa [mkEdge, j.prop] using hj
  · rintro ⟨i' | e, he⟩
    · exact False.elim he
    · change i ∈ e.val at he
      obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.mp e.prop
      have hi : i = a ∨ i = b := by simpa [h] using he
      rcases hi with rfl | rfl
      · exact ⟨⟨b, hab.symm⟩, Subtype.ext (congrArg Sum.inr (Subtype.ext h.symm))⟩
      · refine ⟨⟨a, hab⟩, Subtype.ext (congrArg Sum.inr (Subtype.ext ?_))⟩
        simpa [mkEdge, Finset.pair_comm] using h.symm

private def rightNeighbors (e : Edge n) :
    ↥e.val ≃ (subdivision n).neighborSet (Sum.inr e) := by
  refine Equiv.ofBijective (fun i => ⟨Sum.inl i.val, i.prop⟩) ⟨?_, ?_⟩
  · intro i j hij
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val hij))
  · rintro ⟨i | e', hi⟩
    · exact ⟨⟨i, hi⟩, rfl⟩
    · exact False.elim hi

private theorem card_left (i : Fin n) :
    Nat.card ↥((subdivision n).neighborSet (Sum.inl i)) = n - 1 := by
  have e : {j : Fin n // j ≠ i} ≃ ↥(Finset.univ.erase i) :=
    Equiv.subtypeEquivRight (fun j => by simp)
  rw [← Nat.card_congr (leftNeighbors i), Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_coe]
  simp [Finset.card_erase_of_mem]

private theorem card_right (e : Edge n) :
    Nat.card ↥((subdivision n).neighborSet (Sum.inr e)) = 2 := by
  rw [← Nat.card_congr (rightNeighbors e), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact e.prop

private def asIso (f : automorphisms n) : subdivision n ≃g subdivision n where
  toEquiv := f.val
  map_rel_iff' := preserves_adj f.prop _ _

private theorem lift_of_left (f : automorphisms n)
    (hleft : ∀ i : Fin n, ∃ j : Fin n, f.val (Sum.inl i) = Sum.inl j) :
    ∃ p : Equiv.Perm (Fin n), lift p = f.val := by
  choose g hg using hleft
  have hg_inj : Function.Injective g := by
    intro i j hij
    apply Sum.inl.inj
    apply f.val.injective
    rw [hg i, hg j, hij]
  let p : Equiv.Perm (Fin n) :=
    Equiv.ofBijective g ⟨hg_inj, Finite.surjective_of_injective hg_inj⟩
  refine ⟨p, ?_⟩
  ext x
  cases x with
  | inl i => exact (hg i).symm
  | inr e =>
    obtain ⟨i, hi⟩ : ∃ i, i ∈ e.val := Finset.card_pos.mp (by rw [e.prop]; decide)
    have h_adj := (preserves_adj f.prop (Sum.inl i) (Sum.inr e)).mpr hi
    rw [hg i] at h_adj
    cases he : f.val (Sum.inr e) with
    | inl j =>
      rw [he] at h_adj
      exact False.elim h_adj
    | inr e' =>
      change Sum.inr (edgePerm p e) = Sum.inr e'
      apply congrArg Sum.inr
      apply Subtype.ext
      ext j
      obtain ⟨k, rfl⟩ := p.surjective j
      have h := preserves_adj f.prop (Sum.inl k) (Sum.inr e)
      rw [hg k, he] at h
      have h' : p k ∈ e'.val ↔ k ∈ e.val := h
      change p k ∈ e.val.map p.toEmbedding ↔ p k ∈ e'.val
      exact (Finset.mem_map' p.toEmbedding).trans h'.symm

private theorem left_of_ne_three (hn : n ≠ 3) (f : automorphisms n) (i : Fin n) :
    ∃ j : Fin n, f.val (Sum.inl i) = Sum.inl j := by
  cases he : f.val (Sum.inl i) with
  | inl j => exact ⟨j, rfl⟩
  | inr e =>
    have h := Nat.card_congr ((asIso f).mapNeighborSet (Sum.inl i))
    change Nat.card ↥((subdivision n).neighborSet (Sum.inl i)) =
      Nat.card ↥((subdivision n).neighborSet (f.val (Sum.inl i))) at h
    rw [he, card_left, card_right] at h
    omega

private theorem lift_mem_closure (p : Equiv.Perm (Fin n)) :
    lift p ∈ Subgroup.closure (swaps n) := by
  induction p using Equiv.Perm.swap_induction_on with
  | one => rw [lift_one]; exact one_mem _
  | swap_mul p i j _ ih =>
    rw [lift_mul]
    exact mul_mem (Subgroup.subset_closure ⟨(i, j), rfl⟩) ih

private theorem automorphisms_eq_closure (hn : n ≠ 3) :
    automorphisms n = Subgroup.closure (swaps n) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨p, hp⟩ := lift_of_left ⟨f, hf⟩ (left_of_ne_three hn ⟨f, hf⟩)
    change lift p = f at hp
    rw [← hp]
    exact lift_mem_closure p
  · rw [Subgroup.closure_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact lift_mem _


private def oppositeEdge (i : Fin 3) : Edge 3 :=
  ⟨Finset.univ.erase i, by simp [Finset.card_erase_of_mem]⟩

private def opposite : Fin 3 ≃ Edge 3 := by
  refine Equiv.ofBijective oppositeEdge ⟨?_, ?_⟩
  · intro i j h
    by_contra hij
    have hj : i ∈ (oppositeEdge j).val := by simp [oppositeEdge, hij]
    rw [← h] at hj
    simp [oppositeEdge] at hj
  · intro e
    have hcard : (Finset.univ \ e.val).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), e.prop, Finset.card_univ, Fintype.card_fin]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    refine ⟨i, Subtype.ext ?_⟩
    ext j
    have hj : j ∈ Finset.univ \ e.val ↔ j ∈ ({i} : Finset (Fin 3)) := by rw [hi]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at hj
    simpa [oppositeEdge] using (not_congr hj).symm

private theorem mem_opposite (i j : Fin 3) : i ∈ (opposite j).val ↔ i ≠ j := by
  change i ∈ Finset.univ.erase j ↔ _
  simp

private def flip : Equiv.Perm (Vertex 3) :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr opposite.symm opposite)

private theorem flip_sq : flip * flip = 1 := by
  ext x
  cases x with
  | inl i =>
    change Sum.inl (opposite.symm (opposite i)) = Sum.inl i
    rw [Equiv.symm_apply_apply]
  | inr e =>
    change Sum.inr (opposite (opposite.symm e)) = Sum.inr e
    rw [Equiv.apply_symm_apply]

private theorem flip_mem : flip ∈ automorphisms 3 := by
  intro x y
  cases x with
  | inl i =>
    cases y with
    | inl j => rfl
    | inr e =>
      obtain ⟨j, rfl⟩ := opposite.surjective e
      change opposite.symm (opposite j) ∈ (opposite i).val ↔ i ∈ (opposite j).val
      rw [Equiv.symm_apply_apply, mem_opposite, mem_opposite, ne_comm]
  | inr e =>
    cases y with
    | inl i =>
      obtain ⟨j, rfl⟩ := opposite.surjective e
      change opposite.symm (opposite j) ∈ (opposite i).val ↔ i ∈ (opposite j).val
      rw [Equiv.symm_apply_apply, mem_opposite, mem_opposite, ne_comm]
    | inr e' => rfl

private theorem adjacent_sides {x y : Vertex n} (h : (subdivision n).Adj x y) :
    x.isLeft = !y.isLeft := by
  cases x <;> cases y <;> first | rfl | exact False.elim h

private theorem left_images_same_side (f : automorphisms n) (i j : Fin n) :
    (f.val (Sum.inl i)).isLeft = (f.val (Sum.inl j)).isLeft := by
  by_cases h : i = j
  · rw [h]
  · let e : Edge n := ⟨{i, j}, Finset.card_eq_two.mpr ⟨i, j, h, rfl⟩⟩
    have hi : (subdivision n).Adj (Sum.inl i) (Sum.inr e) := by
      change i ∈ e.val
      simp [e]
    have hj : (subdivision n).Adj (Sum.inl j) (Sum.inr e) := by
      change j ∈ e.val
      simp [e]
    exact (adjacent_sides ((preserves_adj f.prop _ _).mpr hi)).trans
      (adjacent_sides ((preserves_adj f.prop _ _).mpr hj)).symm

private theorem classify_three (f : automorphisms 3) :
    ∃ p : Equiv.Perm (Fin 3), f.val = lift p ∨ f.val = flip * lift p := by
  cases h : f.val (Sum.inl 0) with
  | inl j =>
    have hleft : ∀ i : Fin 3, ∃ k : Fin 3, f.val (Sum.inl i) = Sum.inl k := by
      intro i
      have hs := left_images_same_side f i 0
      rw [h] at hs
      cases hi : f.val (Sum.inl i) with
      | inl k => exact ⟨k, rfl⟩
      | inr e => rw [hi] at hs; contradiction
    obtain ⟨p, hp⟩ := lift_of_left f hleft
    exact ⟨p, Or.inl hp.symm⟩
  | inr e =>
    let f' : automorphisms 3 := ⟨flip * f.val, mul_mem flip_mem f.prop⟩
    have hleft : ∀ i : Fin 3, ∃ k : Fin 3, f'.val (Sum.inl i) = Sum.inl k := by
      intro i
      have hs := left_images_same_side f i 0
      rw [h] at hs
      cases hi : f.val (Sum.inl i) with
      | inl k => rw [hi] at hs; contradiction
      | inr e' =>
        refine ⟨opposite.symm e', ?_⟩
        change flip (f.val (Sum.inl i)) = Sum.inl (opposite.symm e')
        rw [hi]
        rfl
    obtain ⟨p, hp⟩ := lift_of_left f' hleft
    have hp' : lift p = flip * f.val := hp
    have hprod := congrArg (fun x => flip * x) hp'
    rw [← mul_assoc, flip_sq, one_mul] at hprod
    exact ⟨p, Or.inr hprod.symm⟩

private theorem automorphisms_three_eq_closure :
    automorphisms 3 = Subgroup.closure (insert flip (swaps 3)) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨p, hp⟩ := classify_three ⟨f, hf⟩
    change f = lift p ∨ f = flip * lift p at hp
    have hl := Subgroup.closure_mono (Set.subset_insert flip (swaps 3)) (lift_mem_closure p)
    rcases hp with hp | hp
    · rw [hp]
      exact hl
    · rw [hp]
      exact mul_mem (Subgroup.subset_closure (Set.mem_insert _ _)) hl
  · rw [Subgroup.closure_le]
    rintro f (rfl | ⟨⟨i, j⟩, rfl⟩)
    · exact flip_mem
    · exact lift_mem _

private def liftAut (p : Equiv.Perm (Fin n)) : automorphisms n :=
  ⟨lift p, lift_mem p⟩

private theorem card_automorphisms_of_ne_three (hn : n ≠ 3) :
    Nat.card ↥(automorphisms n) = n.factorial := by
  have hinj : Function.Injective (liftAut (n := n)) :=
    fun _ _ h => lift_injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective (liftAut (n := n)) := by
    intro f
    obtain ⟨p, hp⟩ := lift_of_left f (left_of_ne_three hn f)
    exact ⟨p, Subtype.ext hp⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

private def specialLift : Bool × Equiv.Perm (Fin 3) → automorphisms 3
  | (false, p) => liftAut p
  | (true, p) => ⟨flip * lift p, mul_mem flip_mem (lift_mem p)⟩

private theorem specialLift_injective : Function.Injective specialLift := by
  rintro ⟨b, p⟩ ⟨c, q⟩ h
  cases b <;> cases c
  · have hpq : lift p = lift q := congrArg Subtype.val h
    rw [lift_injective hpq]
  · have he := congrArg (fun f : automorphisms 3 => f.val (Sum.inl 0)) h
    change Sum.inl (p 0) = Sum.inr (opposite (q 0)) at he
    cases he
  · have he := congrArg (fun f : automorphisms 3 => f.val (Sum.inl 0)) h
    change Sum.inr (opposite (p 0)) = Sum.inl (q 0) at he
    cases he
  · have hpq : flip * lift p = flip * lift q := congrArg Subtype.val h
    rw [lift_injective (mul_left_cancel hpq)]

private theorem specialLift_surjective : Function.Surjective specialLift := by
  intro f
  obtain ⟨p, hp | hp⟩ := classify_three f
  · exact ⟨(false, p), Subtype.ext hp.symm⟩
  · exact ⟨(true, p), Subtype.ext hp.symm⟩

private theorem card_automorphisms_three : Nat.card ↥(automorphisms 3) = 12 := by
  rw [← Nat.card_congr (Equiv.ofBijective specialLift ⟨specialLift_injective, specialLift_surjective⟩)]
  norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]

end

end OMA.P_mo_177927

open OMA.S_mo_177927 OMA.P_mo_177927 in
theorem OMA.solution : type_of% @OMA.S_mo_177927.main := by
  refine ⟨fun n hn => automorphisms_eq_closure hn, ?_, ?_⟩
  · exact ⟨flip, fun i => ⟨(oppositeEdge i).prop, rfl⟩, flip_sq, automorphisms_three_eq_closure⟩
  · intro n
    by_cases hn : n = 3
    · subst n
      simpa using card_automorphisms_three
    · simpa [hn] using card_automorphisms_of_ne_three hn
