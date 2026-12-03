import OMAStatements.S_mo_263200
import Mathlib

namespace OMA.P_mo_263200

open OMA.S_mo_263200
open scoped BigOperators

private abbrev V := BinaryVector

private lemma bit_eq_one {b : ZMod 2} (h : b ≠ 0) : b = 1 := by
  have check : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  exact check b h

private lemma pivot_exists {g : ℕ} {a : V g} (h : a ≠ 0) :
    (Finset.univ.filter fun i => a i ≠ 0).Nonempty := by
  by_contra hn
  apply h
  funext i
  change a i = 0
  by_contra hi
  exact hn ⟨i, by simp [hi]⟩

private def pivot {g : ℕ} (a : V g) (h : a ≠ 0) : Fin g :=
  (Finset.univ.filter fun i => a i ≠ 0).min' (pivot_exists h)

private lemma pivot_value {g : ℕ} (a : V g) (h : a ≠ 0) : a (pivot a h) = 1 := by
  apply bit_eq_one
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (pivot_exists h))).2

private def eraseBit {g : ℕ} (b : V g) (i : Fin g) : V g :=
  Function.update b i 0

private lemma erase_value {g : ℕ} (b : V g) (i : Fin g) : eraseBit b i i = 0 := by
  simp [eraseBit]

private lemma parity_erase {g : ℕ} (a b : V g) (i : Fin g) (hi : a i = 1) :
    parity (a, b) = b i + parity (a, eraseBit b i) := by
  classical
  unfold parity
  have he :
      (∑ j ∈ Finset.univ.erase i, a j * eraseBit b i j) =
        ∑ j ∈ Finset.univ.erase i, a j * b j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [eraseBit, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← Finset.add_sum_erase Finset.univ (fun j => a j * eraseBit b i j) (Finset.mem_univ i)]
  rw [he, erase_value, mul_zero, zero_add]
  rw [← Finset.add_sum_erase Finset.univ (fun j => a j * b j) (Finset.mem_univ i), hi, one_mul]

private lemma parity_zero_left {g : ℕ} (b : V g) : parity (0, b) = 0 := by
  simp [parity]

private lemma double_zero {g : ℕ} (a : V g) : a + a = 0 :=
  ZModModule.add_self a

private def pair {α : Type} [DecidableEq α] (x y : α) (h : x ≠ y) : Pairs α :=
  ⟨{x, y}, Finset.card_eq_two.mpr ⟨x, y, h, rfl⟩⟩

private lemma translate_ne {g : ℕ} (x a : V g) (ha : a ≠ 0) : x ≠ x + a := by
  intro h
  apply ha
  exact add_left_cancel (show x + a = x + 0 by simpa using h.symm)

private abbrev Slice (g : ℕ) (r : ZMod 2) :=
  {c : Characteristic g // parity c = r ∧ c.1 ≠ 0}

/-- The pivot distinguishes the two endpoints of the pair. -/
private noncomputable def toPair {g : ℕ} {r : ZMod 2} (c : Slice g r) : Pairs (V g) :=
  let a := c.val.1
  let x := eraseBit c.val.2 (pivot a c.property.2)
  pair x (x + a) (translate_ne x a c.property.2)

private lemma pair_sum {g : ℕ} {r : ZMod 2} (c : Slice g r) :
    (∑ x ∈ (toPair c).val, x) = c.val.1 := by
  classical
  let a := c.val.1
  let x := eraseBit c.val.2 (pivot a c.property.2)
  change ∑ v ∈ ({x, x + a} : Finset (V g)), v = a
  rw [Finset.sum_pair (translate_ne x a c.property.2), ← add_assoc, double_zero, zero_add]

private lemma toPair_injective {g : ℕ} {r : ZMod 2} :
    Function.Injective (toPair (g := g) (r := r)) := by
  classical
  intro c d h
  have ha : c.val.1 = d.val.1 := (pair_sum c).symm.trans (h ▸ pair_sum d)
  obtain ⟨⟨a, b⟩, hb, ha0⟩ := c
  obtain ⟨⟨a', b'⟩, hb', ha0'⟩ := d
  change a = a' at ha
  subst a'
  let i := pivot a ha0
  let x := eraseBit b i
  let y := eraseBit b' i
  have hp : ({x, x + a} : Finset (V g)) = {y, y + a} := congrArg Subtype.val h
  have hm : x ∈ ({y, y + a} : Finset (V g)) := by
    rw [← hp]
    simp
  have hxy : x = y := by
    rcases Finset.mem_insert.mp hm with hm | hm
    · exact hm
    · have he := congrFun (Finset.mem_singleton.mp hm) i
      change x i = y i + a i at he
      have hi : a i = 1 := pivot_value a ha0
      simp [x, y, erase_value, hi] at he
  apply Subtype.ext
  change (a, b) = (a, b')
  congr 1
  have hi : a i = 1 := pivot_value a ha0
  have hbit : b i = b' i := by
    have hl := parity_erase a b i hi
    have hr := parity_erase a b' i hi
    change parity (a, b) = b i + parity (a, x) at hl
    change parity (a, b') = b' i + parity (a, y) at hr
    rw [hb, hxy] at hl
    rw [hb'] at hr
    exact add_right_cancel (hl.symm.trans hr)
  funext j
  by_cases hj : j = i
  · simpa [hj] using hbit
  · simpa [x, y, eraseBit, Function.update_of_ne hj] using congrFun hxy j

private lemma toPair_surjective {g : ℕ} {r : ZMod 2} :
    Function.Surjective (toPair (g := g) (r := r)) := by
  classical
  intro s
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp s.property
  let a := x + y
  have hxa : x + a = y := by rw [show a = x + y from rfl, ← add_assoc, double_zero, zero_add]
  have hya : y + a = x := by
    rw [show a = x + y from rfl, add_comm x y, ← add_assoc, double_zero, zero_add]
  have ha : a ≠ 0 := by
    intro h
    apply hxy
    simpa [h] using hxa
  let i := pivot a ha
  have hi : a i = 1 := pivot_value a ha
  have hchoose : ∀ u v : ZMod 2, u + v = 1 → u = 0 ∨ v = 0 := by decide
  have hz : x i = 0 ∨ y i = 0 := hchoose (x i) (y i) hi
  obtain ⟨z, hz, hs⟩ : ∃ z : V g, z i = 0 ∧ s.val = {z, z + a} := by
    rcases hz with hx | hy
    · exact ⟨x, hx, by simpa [hxa] using hs⟩
    · exact ⟨y, hy, by simpa [hya, Finset.pair_comm x y] using hs⟩
  -- The parity determines the unique bit that can be restored at the pivot.
  let b := Function.update z i (r - parity (a, z))
  have he : eraseBit b i = z := by
    funext j
    by_cases hj : j = i
    · simp [hj, erase_value, hz]
    · simp [eraseBit, b, Function.update_of_ne hj]
  have hp : parity (a, b) = r := by
    rw [parity_erase a b i hi, he]
    simp [b]
  refine ⟨⟨(a, b), hp, ha⟩, Subtype.ext ?_⟩
  change ({eraseBit b i, eraseBit b i + a} : Finset (V g)) = s.val
  rw [he, hs]

private noncomputable def sliceEquiv (g : ℕ) (r : ZMod 2) :
    Slice g r ≃ Pairs (V g) :=
  Equiv.ofBijective toPair ⟨toPair_injective, toPair_surjective⟩

private def someEmbedding (α : Type) : α ↪ Option α :=
  ⟨some, fun _ _ h => Option.some.inj h⟩

private def liftPair {α : Type} (s : Pairs α) : Pairs (Option α) :=
  ⟨s.val.map (someEmbedding α), by simpa using s.property⟩

private lemma liftPair_injective {α : Type} : Function.Injective (liftPair (α := α)) := by
  intro s t h
  exact Subtype.ext (Finset.map_injective (someEmbedding α) (congrArg Subtype.val h))

private lemma none_not_mem_liftPair {α : Type} (s : Pairs α) :
    none ∉ (liftPair s).val := by
  simp [liftPair, someEmbedding]

private noncomputable def evenPair {g : ℕ}
    (c : {c : Characteristic g // parity c = 0}) : Pairs (Option (V g)) := by
  classical
  exact if h : c.val.1 = 0 then
    pair none (some c.val.2) (by simp)
  else
    liftPair (sliceEquiv g 0 ⟨c.val, c.property, h⟩)

private lemma evenPair_injective {g : ℕ} : Function.Injective (evenPair (g := g)) := by
  classical
  intro c d he
  unfold evenPair at he
  split at he <;> rename_i hc <;> split at he <;> rename_i hd
  · have hs := congrArg Subtype.val he
    change ({none, some c.val.2} : Finset (Option (V g))) = {none, some d.val.2} at hs
    have hm : some c.val.2 ∈ ({none, some d.val.2} : Finset (Option (V g))) := by
      rw [← hs]
      simp
    have hb : c.val.2 = d.val.2 := by simpa using hm
    exact Subtype.ext (Prod.ext (hc.trans hd.symm) hb)
  · have hm : none ∈ (pair (α := Option (V g)) none (some c.val.2) (by simp)).val := by
      simp [pair]
    rw [he] at hm
    exact (none_not_mem_liftPair _ hm).elim
  · have hm : none ∈ (pair (α := Option (V g)) none (some d.val.2) (by simp)).val := by
      simp [pair]
    rw [← he] at hm
    exact (none_not_mem_liftPair _ hm).elim
  · have h := (sliceEquiv g 0).injective (liftPair_injective he)
    exact Subtype.ext (congrArg (fun t : Slice g 0 => t.val) h)

private lemma evenPair_surjective {g : ℕ} : Function.Surjective (evenPair (g := g)) := by
  classical
  intro s
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp s.property
  cases x with
  | none =>
    cases y with
    | none => exact (hxy rfl).elim
    | some y =>
      refine ⟨⟨(0, y), parity_zero_left y⟩, Subtype.ext ?_⟩
      simp [evenPair, pair, hs]
  | some x =>
    cases y with
    | none =>
      refine ⟨⟨(0, x), parity_zero_left x⟩, Subtype.ext ?_⟩
      simp [evenPair, pair, hs, Finset.pair_comm none (some x)]
    | some y =>
      have hxy' : x ≠ y := fun h => hxy (congrArg some h)
      let q := pair x y hxy'
      let c := (sliceEquiv g 0).symm q
      refine ⟨⟨c.val, c.property.1⟩, Subtype.ext ?_⟩
      have he : sliceEquiv g 0 c = q := (sliceEquiv g 0).apply_symm_apply q
      change (if h : c.val.1 = 0 then
          pair none (some c.val.2) (by simp)
        else liftPair (sliceEquiv g 0 ⟨c.val, c.property.1, h⟩)).val = s.val
      rw [dif_neg c.property.2]
      change (liftPair (sliceEquiv g 0 c)).val = s.val
      rw [he, hs]
      simp [q, liftPair, pair, someEmbedding] <;> rfl

private def oddSlice (g : ℕ) :
    {c : Characteristic g // parity c = 1} ≃ Slice g 1 where
  toFun c := ⟨c.val, c.property, by
    intro h
    have he : c.val = (0, c.val.2) := Prod.ext h rfl
    have hc := c.property
    rw [he, parity_zero_left] at hc
    exact zero_ne_one hc⟩
  invFun c := ⟨c.val, c.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

end OMA.P_mo_263200

theorem OMA.solution : type_of% @OMA.S_mo_263200.main := by
  intro g
  exact ⟨⟨Equiv.ofBijective _ ⟨OMA.P_mo_263200.evenPair_injective,
      OMA.P_mo_263200.evenPair_surjective⟩⟩,
    ⟨(OMA.P_mo_263200.oddSlice g).trans (OMA.P_mo_263200.sliceEquiv g 1)⟩⟩
