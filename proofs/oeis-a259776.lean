import OMAStatements.S_oeis_a259776
import Mathlib

-- The transpose orbit count also appears in Theorem 5.2 of
-- https://arxiv.org/html/2609.23224v1.
noncomputable section

namespace OMA.P_oeis_a259776

open Finset
open Classical

-- Slot zero is the newest exposed vertex and slot k is the oldest.
-- The two sets have equal size because each edge matches one row and one column.
abbrev Slot (k : ℕ) := Fin (k + 1)

abbrev Frontier (k : ℕ) :=
  {s : Finset (Slot k) × Finset (Slot k) // s.1.card = s.2.card}

def transpose {k : ℕ} (s : Frontier k) : Frontier k :=
  ⟨s.val.swap, s.prop.symm⟩

theorem transpose_transpose {k : ℕ} (s : Frontier k) : transpose (transpose s) = s := by
  rfl

def empty (k : ℕ) : Frontier k := ⟨(∅, ∅), rfl⟩

def appendIf {α : Type*} [DecidableEq α] (s : Finset α) (x : α) (use : Bool) :
    Finset α :=
  if use then insert x s else s

theorem mem_appendIf {α : Type*} [DecidableEq α] {s : Finset α} {x y : α} {b : Bool} :
    x ∈ appendIf s y b ↔ x ∈ s ∨ (x = y ∧ b = true) := by
  cases b <;> simp [appendIf, or_comm]

-- The oldest exposed vertex must match the new vertex on the opposite side.
-- All surviving slots age by one. The new vertex is exposed when that match
-- was unnecessary.
def compulsoryPart {k : ℕ} (s t : Finset (Slot k)) : Finset (Slot k) :=
  appendIf ((s.erase (Fin.last k)).map (finRotate _).toEmbedding) 0
    (decide (Fin.last k ∉ t))

def undoPart {k : ℕ} (s t : Finset (Slot k)) : Finset (Slot k) :=
  appendIf ((s.erase 0).map (finRotate _).symm.toEmbedding) (Fin.last k)
    (decide ((0 : Slot k) ∉ t))

theorem mem_compulsoryPart {k : ℕ} (s t : Finset (Slot k)) (i : Slot k) :
    i ∈ compulsoryPart s t ↔
      (i ≠ 0 ∧ (finRotate _).symm i ∈ s) ∨ (i = 0 ∧ Fin.last k ∉ t) := by
  rw [compulsoryPart, mem_appendIf]
  have hlast : (finRotate (k+1)).symm (0 : Slot k) = Fin.last k :=
    (finRotate (k+1)).symm_apply_eq.mpr (finRotate_last).symm
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_erase, decide_eq_true_eq]
  have haux : (∃ a, (a ≠ Fin.last k ∧ a ∈ s) ∧ finRotate (k+1) a = i) ↔
      i ≠ 0 ∧ (finRotate (k+1)).symm i ∈ s := by
    constructor
    · rintro ⟨a, ⟨ha, hs⟩, rfl⟩
      refine ⟨?_, by simpa using hs⟩
      intro h
      apply ha
      exact (finRotate (k+1)).injective (h.trans finRotate_last.symm)
    · rintro ⟨hi, hs⟩
      refine ⟨_, ⟨?_, hs⟩, (finRotate (k+1)).apply_symm_apply i⟩
      intro h
      exact hi (by rw [← (finRotate (k+1)).apply_symm_apply i, h, finRotate_last])
  rw [haux]

theorem mem_undoPart {k : ℕ} (s t : Finset (Slot k)) (i : Slot k) :
    i ∈ undoPart s t ↔
      (i ≠ Fin.last k ∧ finRotate _ i ∈ s) ∨ (i = Fin.last k ∧ (0 : Slot k) ∉ t) := by
  rw [undoPart, mem_appendIf]
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_erase, decide_eq_true_eq]
  have haux : (∃ a, (a ≠ 0 ∧ a ∈ s) ∧ (finRotate (k+1)).symm a = i) ↔
      i ≠ Fin.last k ∧ finRotate (k+1) i ∈ s := by
    constructor
    · rintro ⟨a, ⟨ha, hs⟩, rfl⟩
      constructor
      · intro h
        apply ha
        rw [← (finRotate (k+1)).apply_symm_apply a, h, finRotate_last]
      · simpa using hs
    · rintro ⟨hi, hs⟩
      refine ⟨_, ⟨?_, hs⟩, (finRotate (k+1)).symm_apply_apply i⟩
      intro h
      exact hi ((finRotate (k+1)).injective (h.trans finRotate_last.symm))
  rw [haux]

theorem card_compulsoryPart {k : ℕ} (s t : Finset (Slot k)) :
    (compulsoryPart s t).card =
      s.card + (if Fin.last k ∈ t then 0 else 1) - (if Fin.last k ∈ s then 1 else 0) := by
  have hz : (0 : Slot k) ∉ (s.erase (Fin.last k)).map (finRotate _).toEmbedding := by
    simp only [mem_map, Equiv.toEmbedding_apply, mem_erase]
    rintro ⟨i, ⟨hi, _⟩, h⟩
    exact hi ((finRotate (k+1)).injective (h.trans finRotate_last.symm))
  rw [compulsoryPart]
  by_cases ht : Fin.last k ∈ t
  · simp only [ht, not_true_eq_false, decide_false, appendIf, Bool.false_eq_true, ↓reduceIte,
      if_true, add_zero, card_map]
    by_cases hs : Fin.last k ∈ s <;> simp [hs, card_erase_of_mem, erase_eq_of_notMem]
  · simp only [ht, not_false_eq_true, decide_true, appendIf, ↓reduceIte, if_false]
    rw [card_insert_of_notMem hz, card_map]
    by_cases hs : Fin.last k ∈ s
    · have hc := card_pos.mpr ⟨_, hs⟩
      rw [card_erase_of_mem hs, if_pos hs]
      omega
    · rw [erase_eq_of_notMem hs, if_neg hs, Nat.sub_zero]

theorem card_undoPart {k : ℕ} (s t : Finset (Slot k)) :
    (undoPart s t).card =
      s.card + (if (0 : Slot k) ∈ t then 0 else 1) - (if (0 : Slot k) ∈ s then 1 else 0) := by
  have hz : Fin.last k ∉ (s.erase 0).map (finRotate _).symm.toEmbedding := by
    simp only [mem_map, Equiv.toEmbedding_apply, mem_erase]
    rintro ⟨i, ⟨hi, _⟩, h⟩
    apply hi
    rw [← (finRotate (k+1)).apply_symm_apply i, h, finRotate_last]
  rw [undoPart]
  by_cases ht : (0 : Slot k) ∈ t
  · simp only [ht, not_true_eq_false, decide_false, appendIf, Bool.false_eq_true, ↓reduceIte,
      if_true, add_zero, card_map]
    by_cases hs : (0 : Slot k) ∈ s <;> simp [hs, card_erase_of_mem, erase_eq_of_notMem]
  · simp only [ht, not_false_eq_true, decide_true, appendIf, ↓reduceIte, if_false]
    rw [card_insert_of_notMem hz, card_map]
    by_cases hs : (0 : Slot k) ∈ s
    · have hc := card_pos.mpr ⟨_, hs⟩
      rw [card_erase_of_mem hs, if_pos hs]
      omega
    · rw [erase_eq_of_notMem hs, if_neg hs, Nat.sub_zero]

def compulsory {k : ℕ} (s : Frontier k) : Frontier k :=
  ⟨(compulsoryPart s.val.1 s.val.2, compulsoryPart s.val.2 s.val.1), by
    rw [card_compulsoryPart, card_compulsoryPart]
    have hs := s.prop
    split_ifs <;> omega⟩

def undo {k : ℕ} (s : Frontier k) : Frontier k :=
  ⟨(undoPart s.val.1 s.val.2, undoPart s.val.2 s.val.1), by
    rw [card_undoPart, card_undoPart]
    have hs := s.prop
    split_ifs <;> omega⟩

theorem undo_compulsoryPart {k : ℕ} (s t : Finset (Slot k)) :
    undoPart (compulsoryPart s t) (compulsoryPart t s) = s := by
  ext i
  rw [mem_undoPart, mem_compulsoryPart, mem_compulsoryPart]
  have hi : finRotate (k+1) i = 0 ↔ i = Fin.last k := by
    rw [← finRotate_last (n := k)]
    exact (finRotate (k+1)).injective.eq_iff
  by_cases hh : i = Fin.last k
  · subst i
    simp only [finRotate_last]
    tauto
  · have hzero : finRotate (k+1) i ≠ 0 := fun h => hh (hi.mp h)
    simp only [Equiv.symm_apply_apply]
    tauto

theorem compulsory_undoPart {k : ℕ} (s t : Finset (Slot k)) :
    compulsoryPart (undoPart s t) (undoPart t s) = s := by
  ext i
  rw [mem_compulsoryPart, mem_undoPart, mem_undoPart]
  have hi : (finRotate (k+1)).symm i = Fin.last k ↔ i = 0 := by
    rw [Equiv.symm_apply_eq, finRotate_last]
  by_cases hh : i = 0
  · have he := hi.mpr hh
    subst i
    simp only [he, finRotate_last]
    tauto
  · have hlast : (finRotate (k+1)).symm i ≠ Fin.last k := fun h => hh (hi.mp h)
    simp only [Equiv.apply_symm_apply]
    tauto

def compulsoryEquiv (k : ℕ) : Equiv.Perm (Frontier k) where
  toFun := compulsory
  invFun := undo
  left_inv s := Subtype.ext (Prod.ext (undo_compulsoryPart _ _) (undo_compulsoryPart _ _))
  right_inv s := Subtype.ext (Prod.ext (compulsory_undoPart _ _) (compulsory_undoPart _ _))

theorem transpose_compulsory {k : ℕ} (s : Frontier k) :
    transpose (compulsory s) = compulsory (transpose s) := by
  rfl

def validPart {k : ℕ} (s t : Finset (Slot k)) : Option (Slot k) → Prop
  | none => True
  | some i => i ≠ 0 ∧ i ∈ s ∧ (0 : Slot k) ∈ t

def eraseChosen {k : ℕ} (s : Finset (Slot k)) : Option (Slot k) → Finset (Slot k)
  | none => s
  | some i => s.erase i

def consume {k : ℕ} (s : Finset (Slot k)) (r c : Option (Slot k)) : Finset (Slot k) :=
  eraseChosen (eraseChosen s r) (c.map fun _ => 0)

theorem card_consume {k : ℕ} {s t : Finset (Slot k)} {r c : Option (Slot k)}
    (hr : validPart s t r) (hc : validPart t s c) :
    (consume s r c).card =
      s.card - ((if r.isSome then 1 else 0) + (if c.isSome then 1 else 0)) := by
  cases r <;> cases c <;> simp [consume, eraseChosen, validPart] at *
  · rw [card_erase_of_mem hc.2.2]
  · rw [card_erase_of_mem hr.2.1]
  · rename_i i j
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hr.1, hc.2.2⟩),
      card_erase_of_mem hr.2.1]
    omega

abbrev Moves {k : ℕ} (s : Frontier k) :=
  {rc : Option (Slot k) × Option (Slot k) //
    validPart s.val.1 s.val.2 rc.1 ∧ validPart s.val.2 s.val.1 rc.2}

def applyMove {k : ℕ} (s : Frontier k) (m : Moves s) : Frontier k :=
  ⟨(consume s.val.1 m.val.1 m.val.2, consume s.val.2 m.val.2 m.val.1), by
    rw [card_consume m.prop.1 m.prop.2, card_consume m.prop.2 m.prop.1, s.prop, add_comm]⟩

def noMove {k : ℕ} (s : Frontier k) : Moves s := ⟨(none, none), trivial, trivial⟩

theorem apply_noMove {k : ℕ} (s : Frontier k) : applyMove s (noMove s) = s := rfl

theorem move_decreases {k : ℕ} {s : Frontier k} {m : Moves s} (hm : m ≠ noMove s) :
    (applyMove s m).val.1.card < s.val.1.card := by
  change (consume s.val.1 m.val.1 m.val.2).card < s.val.1.card
  rw [card_consume m.prop.1 m.prop.2]
  obtain ⟨⟨r, c⟩, hr, hc⟩ := m
  cases r with
  | none =>
    cases c with
    | none => exact (hm rfl).elim
    | some j =>
      have hp : 0 < s.val.1.card := card_pos.mpr ⟨0, hc.2.2⟩
      change s.val.1.card - 1 < s.val.1.card
      omega
  | some i =>
    have hp : 0 < s.val.1.card := card_pos.mpr ⟨i, hr.2.1⟩
    cases c
    · change s.val.1.card - 1 < s.val.1.card
      omega
    · change s.val.1.card - 2 < s.val.1.card
      omega

def transposeMove {k : ℕ} {s : Frontier k} (m : Moves s) : Moves (transpose s) :=
  ⟨m.val.swap, m.prop.2, m.prop.1⟩

theorem transpose_applyMove {k : ℕ} {s : Frontier k} (m : Moves s) :
    transpose (applyMove s m) = applyMove (transpose s) (transposeMove m) := rfl


noncomputable def code {k : ℕ} (s : Finset (Slot k)) : ℕ :=
  (Fintype.equivFin (Finset (Slot k)) s).val

theorem code_injective (k : ℕ) : Function.Injective (code (k := k)) := by
  intro s t h
  apply (Fintype.equivFin (Finset (Slot k))).injective
  exact Fin.ext h

abbrev Symmetric (k : ℕ) :=
  {s : Frontier k // code s.val.1 ≤ code s.val.2}

noncomputable def canonical {k : ℕ} (s : Frontier k) : Symmetric k :=
  if h : code s.val.1 ≤ code s.val.2 then ⟨s, h⟩
  else ⟨transpose s, Nat.le_of_lt (Nat.lt_of_not_ge h)⟩

theorem canonical_val {k : ℕ} (s : Frontier k) :
    (canonical s).val = s ∨ (canonical s).val = transpose s := by
  unfold canonical
  split <;> simp

theorem canonical_self {k : ℕ} (s : Symmetric k) : canonical s.val = s := by
  simp [canonical, s.prop]

theorem canonical_transpose {k : ℕ} (s : Frontier k) :
    canonical (transpose s) = canonical s := by
  by_cases h₁ : code s.val.1 < code s.val.2
  · simp [canonical, transpose, h₁.le, not_le_of_gt h₁]
  · by_cases h₂ : code s.val.2 < code s.val.1
    · simp [canonical, transpose, h₂.le, not_le_of_gt h₂]
    · have he : s.val.1 = s.val.2 := code_injective k (by omega)
      congr 1
      apply Subtype.ext
      exact Prod.ext he.symm he

theorem canonical_compulsory {k : ℕ} (s : Frontier k) :
    canonical (compulsory (canonical s).val) = canonical (compulsory s) := by
  rcases canonical_val s with h | h
  · rw [h]
  · rw [h, ← transpose_compulsory, canonical_transpose]

theorem canonical_undo {k : ℕ} (s : Frontier k) :
    canonical (undo (canonical s).val) = canonical (undo s) := by
  rcases canonical_val s with h | h
  · rw [h]
  · rw [h]
    have he : undo (transpose s) = transpose (undo s) := rfl
    rw [he, canonical_transpose]

noncomputable def compulsorySym (k : ℕ) : Equiv.Perm (Symmetric k) where
  toFun s := canonical (compulsory s.val)
  invFun s := canonical (undo s.val)
  left_inv s := by
    change canonical (undo (canonical (compulsory s.val)).val) = s
    rw [canonical_undo]
    change canonical ((compulsoryEquiv k).symm ((compulsoryEquiv k) s.val)) = s
    rw [Equiv.symm_apply_apply, canonical_self]
  right_inv s := by
    change canonical (compulsory (canonical (undo s.val)).val) = s
    rw [canonical_compulsory]
    change canonical ((compulsoryEquiv k) ((compulsoryEquiv k).symm s.val)) = s
    rw [Equiv.apply_symm_apply, canonical_self]

noncomputable def moveMatrix (k : ℕ) : Matrix (Symmetric k) (Symmetric k) ℤ :=
  fun s t => ((univ.filter fun m : Moves s.val => canonical (applyMove s.val m) = t).card : ℤ)

theorem moveMatrix_diag (k : ℕ) (s : Symmetric k) : moveMatrix k s s = 1 := by
  have he : (univ.filter fun m : Moves s.val => canonical (applyMove s.val m) = s) =
      {noMove s.val} := by
    ext m
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      by_contra hne
      have hlt := move_decreases hne
      rcases canonical_val (applyMove s.val m) with hv | hv
      · rw [h] at hv
        rw [← hv] at hlt
        exact Nat.lt_irrefl _ hlt
      · rw [h] at hv
        have hc : s.val.val.1.card = (applyMove s.val m).val.2.card :=
          congrArg (fun x : Frontier k => x.val.1.card) hv
        rw [(applyMove s.val m).prop, ← hc] at hlt
        exact Nat.lt_irrefl _ hlt
    · rintro rfl
      rw [apply_noMove, canonical_self]
  simp [moveMatrix, he]

theorem moveMatrix_zero_of_not_lt (k : ℕ) (s t : Symmetric k) (hne : s ≠ t)
    (hsize : ¬ t.val.val.1.card < s.val.val.1.card) : moveMatrix k s t = 0 := by
  unfold moveMatrix
  have he : (univ.filter fun m : Moves s.val => canonical (applyMove s.val m) = t) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    have heq := (mem_filter.mp hm).2
    have hnm : m ≠ noMove s.val := by
      rintro rfl
      simp [apply_noMove, canonical_self] at heq
      exact hne heq
    have hlt := move_decreases hnm
    rcases canonical_val (applyMove s.val m) with hv | hv
    · rw [heq] at hv
      rw [← hv] at hlt
      exact hsize hlt
    · rw [heq] at hv
      have hc : t.val.val.1.card = (applyMove s.val m).val.2.card :=
        congrArg (fun x : Frontier k => x.val.1.card) hv
      rw [(applyMove s.val m).prop, ← hc] at hlt
      exact hsize hlt
  rw [he]
  simp

-- Compulsory matches permute the states. Every extra match removes a vertex
-- from each exposed set, so the matrix for the remaining choices has determinant one.
noncomputable def transition (k : ℕ) : Matrix (Symmetric k) (Symmetric k) ℤ :=
  (moveMatrix k).submatrix (compulsorySym k) id

theorem det_of_decreasing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (size : ι → ℕ) (hd : ∀ i, M i i = 1)
    (hz : ∀ i j, i ≠ j → ¬ size j < size i → M i j = 0) : M.det = 1 := by
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [hd]
  · intro p _ hp
    suffices hprod : (∏ i, M (p i) i) = 0 by rw [hprod, mul_zero]
    by_contra hprod
    have hstep (i : ι) : size i ≤ size (p i) := by
      by_cases h : p i = i
      · simp [h]
      · by_contra hn
        exact hprod (Finset.prod_eq_zero (mem_univ i) (hz _ _ h (by omega)))
    have heq : (∑ i, size (p i)) = ∑ i, size i := by
      exact Fintype.sum_equiv p _ _ (fun _ => rfl)
    have hfix (i : ι) : p i = i := by
      by_contra h
      have hlt : size i < size (p i) := by
        by_contra hn
        exact hprod (Finset.prod_eq_zero (mem_univ i) (hz _ _ h hn))
      have hs := Finset.sum_lt_sum (fun j (_ : j ∈ (univ : Finset ι)) => hstep j)
        ⟨i, mem_univ _, hlt⟩
      omega
    exact hp (Equiv.ext hfix)
  · simp

theorem transition_det_ne_zero (k : ℕ) : (transition k).det ≠ 0 := by
  have h := det_of_decreasing (moveMatrix k) (fun s => s.val.val.1.card)
    (moveMatrix_diag k) (moveMatrix_zero_of_not_lt k)
  rw [transition, Matrix.det_permute, h, mul_one]
  exact Units.ne_zero _

theorem matrix_sequence_recurrence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) (u v : ι) :
    ∃ c : Fin (Fintype.card ι) → ℤ,
      (∃ hd : 0 < Fintype.card ι, c ⟨0, hd⟩ ≠ 0) ∧
      ∀ n : ℕ, (M ^ (n + Fintype.card ι)) u v =
        ∑ j : Fin (Fintype.card ι), c j * (M ^ (n + j.1)) u v := by
  classical
  let d := Fintype.card ι
  let P := M.charpoly
  have hp : P.natDegree = d := Matrix.charpoly_natDegree_eq_dim M
  have hl : P.coeff d = 1 := by rw [← hp, M.charpoly_monic.coeff_natDegree]
  have hc₀ : P.coeff 0 ≠ 0 := by
    intro h
    apply hM
    rw [Matrix.det_eq_sign_charpoly_coeff, show M.charpoly.coeff 0 = 0 from h, mul_zero]
  refine ⟨fun j => -P.coeff j.val, ⟨Fintype.card_pos_iff.mpr ⟨u⟩, neg_ne_zero.mpr hc₀⟩, ?_⟩
  intro n
  have h := Matrix.aeval_self_charpoly M
  change Polynomial.aeval M P = 0 at h
  rw [Polynomial.aeval_eq_sum_range, hp, Finset.sum_range_succ, hl, one_smul] at h
  have hm := congrArg (fun A : Matrix ι ι ℤ => (M ^ n * A) u v) h
  simp only [Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, ← pow_add, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_zero, Matrix.zero_apply] at hm
  change (M ^ (n+d)) u v = ∑ j : Fin d, -P.coeff j.val * (M ^ (n+j.val)) u v
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => -P.coeff j * (M ^ (n+j)) u v)]
  simp only [neg_mul, Finset.sum_neg_distrib]
  omega


def frontierEquiv (k : ℕ) :
    Frontier k ≃ {s : Finset (Slot k ⊕ Slot k) // s.card = k+1} where
  toFun s := ⟨s.val.1.disjSum s.val.2ᶜ, by
    rw [card_disjSum, card_compl, Fintype.card_fin, s.prop]
    have h := card_le_univ (s := s.val.2)
    simp only [Fintype.card_fin] at h
    omega⟩
  invFun s := ⟨(s.val.toLeft, s.val.toRightᶜ), by
    have h : s.val.toLeft.card + s.val.toRight.card = k+1 := s.val.card_toLeft_add_card_toRight.trans s.prop
    simp only [card_compl, Fintype.card_fin]
    omega⟩
  left_inv s := by
    apply Subtype.ext
    exact Prod.ext (by simp) (by simp)
  right_inv s := by
    apply Subtype.ext
    simp [toLeft_disjSum_toRight]

theorem card_frontier (k : ℕ) : Fintype.card (Frontier k) = (2*(k+1)).choose (k+1) := by
  rw [Fintype.card_congr (frontierEquiv k)]
  let SS := (univ : Finset (Slot k ⊕ Slot k)).powersetCard (k+1)
  have he : ∀ s : Finset (Slot k ⊕ Slot k), s ∈ SS ↔ s.card = k+1 := by simp [SS]
  rw [Fintype.card_of_subtype SS he]
  simp [SS, card_powersetCard, Fintype.card_sum, two_mul]

abbrev StrictFrontier (k : ℕ) := {s : Frontier k // code s.val.1 < code s.val.2}
abbrev EqualFrontier (k : ℕ) := {s : Frontier k // code s.val.1 = code s.val.2}
abbrev ReverseFrontier (k : ℕ) := {s : Frontier k // ¬ code s.val.1 ≤ code s.val.2}

def reverseEquiv (k : ℕ) : ReverseFrontier k ≃ StrictFrontier k where
  toFun s := ⟨transpose s.val, Nat.lt_of_not_ge s.prop⟩
  invFun s := ⟨transpose s.val, not_le_of_gt s.prop⟩
  left_inv s := Subtype.ext (transpose_transpose s.val)
  right_inv s := Subtype.ext (transpose_transpose s.val)

def equalEquiv (k : ℕ) : EqualFrontier k ≃ Finset (Slot k) where
  toFun s := s.val.val.1
  invFun s := ⟨⟨(s,s),rfl⟩,rfl⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (code_injective k s.prop)
  right_inv _ := rfl

noncomputable def splitSymmetric (k : ℕ) : Symmetric k ≃ StrictFrontier k ⊕ EqualFrontier k where
  toFun s := if h : code s.val.val.1 < code s.val.val.2 then .inl ⟨s.val, h⟩
    else .inr ⟨s.val, Nat.le_antisymm s.prop (Nat.le_of_not_gt h)⟩
  invFun s := s.elim (fun t => ⟨t.val, t.prop.le⟩) (fun t => ⟨t.val, t.prop.le⟩)
  left_inv s := by
    dsimp only
    split <;> rfl
  right_inv s := by
    cases s with
    | inl s => simp [s.prop]
    | inr s => simp [s.prop]

-- Transposition fixes the states with equal row and column subsets.
theorem card_symmetric (k : ℕ) :
    Fintype.card (Symmetric k) = ((2*(k+1)).choose (k+1) + 2^(k+1))/2 := by
  have htotal : Fintype.card (StrictFrontier k) + Fintype.card (Symmetric k) =
      (2*(k+1)).choose (k+1) := by
    rw [← Fintype.card_congr (reverseEquiv k), add_comm,
      ← Fintype.card_sum]
    rw [Fintype.card_congr (Equiv.sumCompl (fun s : Frontier k => code s.val.1 ≤ code s.val.2))]
    exact card_frontier k
  have hparts : Fintype.card (Symmetric k) = Fintype.card (StrictFrontier k) + 2^(k+1) := by
    rw [Fintype.card_congr (splitSymmetric k), Fintype.card_sum, Fintype.card_congr (equalEquiv k)]
    simp [Fintype.card_finset]
  omega


def selectedOK {k : ℕ} (s : Finset (Slot k)) (m : Option (Slot k)) : Prop :=
  (∀ i, m = some i → i ∈ s) ∧ (Fin.last k ∈ s → m = some (Fin.last k))

def dropMandatory {k : ℕ} : Option (Slot k) → Option (Slot k)
  | none => none
  | some i => if i = Fin.last k then none else some (finRotate (k+1) i)

def restoreMandatory {k : ℕ} (s : Finset (Slot k)) (m : Option (Slot k)) : Option (Slot k) :=
  if Fin.last k ∈ s then some (Fin.last k) else m.map (finRotate (k+1)).symm

theorem zero_mem_compulsory {k : ℕ} (s t : Finset (Slot k)) :
    0 ∈ compulsoryPart s t ↔ Fin.last k ∉ t := by
  rw [mem_compulsoryPart]
  tauto

theorem last_of_rot_zero {k : ℕ} (i : Slot k) :
    finRotate (k+1) i = 0 ↔ i = Fin.last k := by
  rw [← finRotate_last (n := k)]
  exact (finRotate (k+1)).injective.eq_iff

def selectedEquiv {k : ℕ} (s t : Finset (Slot k)) :
    {m // selectedOK s m} ≃ {m // validPart (compulsoryPart s t) (compulsoryPart t s) m} where
  toFun m := ⟨dropMandatory m.val, by
    by_cases h : Fin.last k ∈ s
    · rw [m.prop.2 h]
      simp [dropMandatory, validPart]
    · obtain ⟨m, hm⟩ := m
      cases m with
      | none => trivial
      | some i =>
        have hi := hm.1 i rfl
        have hne : i ≠ Fin.last k := by rintro rfl; contradiction
        have hx : finRotate (k+1) i ≠ 0 := (last_of_rot_zero i).not.mpr hne
        have he : dropMandatory (some i) = some (finRotate (k+1) i) := by
          simp [dropMandatory, hne]
        rw [he, validPart]
        exact ⟨hx, (mem_compulsoryPart _ _ _).mpr
          (Or.inl ⟨hx, by simpa only [Equiv.symm_apply_apply] using hi⟩),
          (zero_mem_compulsory _ _).mpr h⟩⟩
  invFun m := ⟨restoreMandatory s m.val, by
    by_cases h : Fin.last k ∈ s
    · simp [restoreMandatory, selectedOK, h]
    · obtain ⟨m, hm⟩ := m
      cases m with
      | none => simp [restoreMandatory, selectedOK, h]
      | some i =>
        have hi := (mem_compulsoryPart _ _ _).mp hm.2.1
        have hzero : i ≠ 0 := hm.1
        have hs : (finRotate (k+1)).symm i ∈ s := by tauto
        simpa [restoreMandatory, selectedOK, h] using hs⟩
  left_inv m := by
    apply Subtype.ext
    change restoreMandatory s (dropMandatory m.val) = m.val
    by_cases h : Fin.last k ∈ s
    · simp [restoreMandatory, h, m.prop.2 h]
    · obtain ⟨m, hm⟩ := m
      cases m with
      | none => simp [restoreMandatory, dropMandatory, h]
      | some i =>
        have hi := hm.1 i rfl
        have hne : i ≠ Fin.last k := by rintro rfl; contradiction
        simp [restoreMandatory, dropMandatory, h, hne, Equiv.symm_apply_apply]
  right_inv m := by
    apply Subtype.ext
    change dropMandatory (restoreMandatory s m.val) = m.val
    obtain ⟨m, hm⟩ := m
    cases m with
    | none =>
      by_cases h : Fin.last k ∈ s <;> simp [restoreMandatory, dropMandatory, h]
    | some i =>
      have hn : Fin.last k ∉ s := (zero_mem_compulsory _ _).mp hm.2.2
      have hne : (finRotate (k+1)).symm i ≠ Fin.last k := by
        intro he
        have hi : i = 0 := by rw [← (finRotate (k+1)).apply_symm_apply i, he, finRotate_last]
        exact hm.1 hi
      rw [restoreMandatory, if_neg hn]
      change (if (finRotate (k+1)).symm i = Fin.last k then none
        else some (finRotate (k+1) ((finRotate (k+1)).symm i))) = some i
      rw [if_neg hne, Equiv.apply_symm_apply]

abbrev Picks {k : ℕ} (s : Frontier k) :=
  {m : Option (Slot k) // selectedOK s.val.1 m} ×
  {m : Option (Slot k) // selectedOK s.val.2 m}

def picksEquiv {k : ℕ} (s : Frontier k) : Picks s ≃ Moves (compulsory s) :=
  ((selectedEquiv s.val.1 s.val.2).prodCongr (selectedEquiv s.val.2 s.val.1)).trans
    { toFun := fun m => ⟨(m.1.val,m.2.val),m.1.prop,m.2.prop⟩
      invFun := fun m => (⟨m.val.1,m.prop.1⟩,⟨m.val.2,m.prop.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

abbrev SquareEdge := ℤ × ℤ

def oldCoordinate {k : ℕ} (i : Slot k) : ℤ := -(i.val : ℤ) - 1

def oldEmbedding (k : ℕ) : Slot k ↪ ℤ :=
  ⟨oldCoordinate, fun i j h => Fin.ext (by unfold oldCoordinate at h; omega)⟩

-- Negative coordinates label the exposed vertices already passed by the cut.
-- Nonnegative coordinates label the vertices still to be processed.
def vertices {k : ℕ} (s : Finset (Slot k)) (n : ℕ) : Finset ℤ :=
  s.map (oldEmbedding k) ∪ Ico 0 (n : ℤ)

theorem mem_vertices {k : ℕ} (s : Finset (Slot k)) (n : ℕ) (i : ℤ) :
    i ∈ vertices s n ↔ (∃ j ∈ s, oldCoordinate j = i) ∨ 0 ≤ i ∧ i < n := by
  simp [vertices, oldEmbedding]
  rfl

def edgeAllowed (k : ℕ) (e : SquareEdge) : Prop :=
  e.1 ≠ e.2 ∧ e.1 ≤ e.2 + k + 1 ∧ e.2 ≤ e.1 + k + 1 ∧ (0 ≤ e.1 ∨ 0 ≤ e.2)

def Matching (L R : Finset ℤ) (ok : SquareEdge → Prop) (E : Finset SquareEdge) : Prop :=
  E.image Prod.fst = L ∧ E.image Prod.snd = R ∧
    (E : Set SquareEdge).InjOn Prod.fst ∧ (E : Set SquareEdge).InjOn Prod.snd ∧
    ∀ e ∈ E, ok e

abbrev Completion {k : ℕ} (s : Frontier k) (n : ℕ) :=
  {E : Finset SquareEdge // Matching (vertices s.val.1 n) (vertices s.val.2 n) (edgeAllowed k) E}

noncomputable instance {k : ℕ} (s : Frontier k) (n : ℕ) : Fintype (Completion s n) :=
  Fintype.ofInjective
    (fun (E : Completion s n) =>
      (⟨E.val, mem_powerset.mpr (by
        intro e he
        have hL := mem_image_of_mem Prod.fst he
        have hR := mem_image_of_mem Prod.snd he
        rw [E.prop.1] at hL
        rw [E.prop.2.1] at hR
        exact mem_product.mpr ⟨hL,hR⟩)⟩ :
        ((vertices s.val.1 n ×ˢ vertices s.val.2 n).powerset : Finset (Finset SquareEdge))))
    (fun _ _ h => Subtype.ext (congrArg
      (fun T : ((vertices s.val.1 n ×ˢ vertices s.val.2 n).powerset : Finset (Finset SquareEdge)) =>
        T.val) h))

def leftEdge {k : ℕ} (i : Slot k) : SquareEdge := (oldCoordinate i, 0)

def rightEdge {k : ℕ} (i : Slot k) : SquareEdge := (0, oldCoordinate i)

def pickedEdges {k : ℕ} {s : Frontier k} (m : Picks s) : Finset SquareEdge :=
  ((m.1.val.map leftEdge).toFinset) ∪ ((m.2.val.map rightEdge).toFinset)

def recent (e : SquareEdge) : Prop := e.1 ≤ 0 ∧ e.2 ≤ 0

theorem mem_pickedEdges {k : ℕ} {s : Frontier k} (m : Picks s) (e : SquareEdge) :
    e ∈ pickedEdges m ↔
      (∃ i, m.1.val = some i ∧ e = leftEdge i) ∨
      (∃ j, m.2.val = some j ∧ e = rightEdge j) := by
  unfold pickedEdges
  cases hr : m.1.val <;> cases hc : m.2.val <;> simp [hr,hc]

theorem pickedEdges_good {k : ℕ} {s : Frontier k} (m : Picks s) (n : ℕ) :
    Matching ((pickedEdges m).image Prod.fst) ((pickedEdges m).image Prod.snd)
      (fun e => edgeAllowed k e ∧ recent e ∧
        e.1 ∈ vertices s.val.1 (n+1) ∧ e.2 ∈ vertices s.val.2 (n+1)) (pickedEdges m) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro a ha b hb h
    obtain ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ := (mem_pickedEdges m a).mp ha <;>
      obtain ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ := (mem_pickedEdges m b).mp hb
    · exact Prod.ext h rfl
    · unfold leftEdge rightEdge oldCoordinate at h
      simp only [Prod.fst] at h
      omega
    · unfold leftEdge rightEdge oldCoordinate at h
      simp only [Prod.fst] at h
      omega
    · have : i = j := Option.some.inj (hi.symm.trans hj)
      subst j
      rfl
  · intro a ha b hb h
    obtain ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ := (mem_pickedEdges m a).mp ha <;>
      obtain ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ := (mem_pickedEdges m b).mp hb
    · have : i = j := Option.some.inj (hi.symm.trans hj)
      subst j
      rfl
    · unfold leftEdge rightEdge oldCoordinate at h
      simp only [Prod.snd] at h
      omega
    · unfold leftEdge rightEdge oldCoordinate at h
      simp only [Prod.snd] at h
      omega
    · exact Prod.ext rfl h
  · intro e he
    rw [mem_pickedEdges] at he
    obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := he
    · refine ⟨?_,?_, (mem_vertices _ _ _).mpr (Or.inl ⟨i,m.1.prop.1 i hi,rfl⟩),
        (mem_vertices _ _ (0 : ℤ)).mpr (Or.inr ⟨by omega, by omega⟩)⟩ <;>
        simp [edgeAllowed, recent, leftEdge, oldCoordinate] <;> omega
    · refine ⟨?_,?_, (mem_vertices _ _ (0 : ℤ)).mpr (Or.inr ⟨by omega, by omega⟩),
        (mem_vertices _ _ _).mpr (Or.inl ⟨i,m.2.prop.1 i hi,rfl⟩)⟩ <;>
        simp [edgeAllowed, recent, rightEdge, oldCoordinate] <;> omega


theorem recent_cases {k n : ℕ} {s : Frontier k} (E : Completion s (n+1))
    {e : SquareEdge} (he : e ∈ E.val) (hr : recent e) :
    (∃ i ∈ s.val.1, e = leftEdge i) ∨ (∃ i ∈ s.val.2, e = rightEdge i) := by
  have hL := mem_image_of_mem Prod.fst he
  have hR := mem_image_of_mem Prod.snd he
  rw [E.prop.1, mem_vertices] at hL
  rw [E.prop.2.1, mem_vertices] at hR
  rcases E.prop.2.2.2.2 e he with ⟨hne, _, _, hsgn⟩
  have hcoord : ∀ i : Slot k, oldCoordinate i < 0 := fun i => by unfold oldCoordinate; omega
  unfold recent at hr
  rcases hL with ⟨i,hi,hei⟩|⟨hi,_⟩ <;> rcases hR with ⟨j,hj,hej⟩|⟨hj,_⟩
  · have h1 := hcoord i
    have h2 := hcoord j
    omega
  · exact Or.inl ⟨i, hi, Prod.ext hei.symm (by omega : e.2 = 0)⟩
  · exact Or.inr ⟨j, hj, Prod.ext (by omega : e.1 = 0) hej.symm⟩
  · apply False.elim
    exact hne (by omega)

theorem last_left_picked {k n : ℕ} {s : Frontier k} (E : Completion s (n+1))
    (h : Fin.last k ∈ s.val.1) : leftEdge (Fin.last k) ∈ E.val := by
  have hmem : oldCoordinate (Fin.last k) ∈ vertices s.val.1 (n+1) :=
    (mem_vertices _ _ _).mpr (Or.inl ⟨_, h, rfl⟩)
  rw [← E.prop.1] at hmem
  obtain ⟨e, he, hcoord⟩ := mem_image.mp hmem
  obtain ⟨_, _, hdist, hsign⟩ := E.prop.2.2.2.2 e he
  have hr : e.2 = 0 := by
    unfold oldCoordinate at hcoord
    simp only [Fin.val_last] at hcoord
    omega
  have heq : e = leftEdge (Fin.last k) := Prod.ext hcoord hr
  exact heq ▸ he

theorem last_right_picked {k n : ℕ} {s : Frontier k} (E : Completion s (n+1))
    (h : Fin.last k ∈ s.val.2) : rightEdge (Fin.last k) ∈ E.val := by
  have hmem : oldCoordinate (Fin.last k) ∈ vertices s.val.2 (n+1) :=
    (mem_vertices _ _ _).mpr (Or.inl ⟨_, h, rfl⟩)
  rw [← E.prop.2.1] at hmem
  obtain ⟨e, he, hcoord⟩ := mem_image.mp hmem
  obtain ⟨_, hdist, _, hsign⟩ := E.prop.2.2.2.2 e he
  have hr : e.1 = 0 := by
    unfold oldCoordinate at hcoord
    simp only [Fin.val_last] at hcoord
    omega
  have heq : e = rightEdge (Fin.last k) := Prod.ext hr hcoord
  exact heq ▸ he

noncomputable def chooseOption {α : Type*} (P : α → Prop) : Option α :=
  if h : ∃ x, P x then some h.choose else none

theorem chooseOption_iff {α : Type*} (P : α → Prop) (huniq : ∀ x y, P x → P y → x = y)
    (x : α) : chooseOption P = some x ↔ P x := by
  unfold chooseOption
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun hx => huniq _ _ h.choose_spec hx⟩
  · rename_i h
    exact ⟨by simp, fun hx => (h ⟨x,hx⟩).elim⟩

noncomputable def readPicks {k n : ℕ} {s : Frontier k} (E : Completion s (n+1)) : Picks s := by
  have hl (i j : Slot k) (hi : leftEdge i ∈ E.val) (hj : leftEdge j ∈ E.val) : i = j :=
    (oldEmbedding k).injective
      (congrArg Prod.fst (E.prop.2.2.2.1 hi hj rfl))
  have hr (i j : Slot k) (hi : rightEdge i ∈ E.val) (hj : rightEdge j ∈ E.val) : i = j :=
    (oldEmbedding k).injective
      (congrArg Prod.snd (E.prop.2.2.1 hi hj rfl))
  refine (⟨chooseOption (fun i => leftEdge i ∈ E.val),?_,?_⟩,
          ⟨chooseOption (fun i => rightEdge i ∈ E.val),?_,?_⟩)
  · intro i hi
    have he := (chooseOption_iff _ hl _).mp hi
    have hrow := mem_image_of_mem Prod.fst he
    rw [E.prop.1, mem_vertices] at hrow
    rcases hrow with ⟨j,hj,hji⟩|⟨h,_⟩
    · exact (show j = i from (oldEmbedding k).injective hji) ▸ hj
    · unfold leftEdge oldCoordinate at h
      simp only [Prod.fst] at h
      omega
  · intro h
    exact (chooseOption_iff _ hl _).mpr (last_left_picked E h)
  · intro i hi
    have he := (chooseOption_iff _ hr _).mp hi
    have hcol := mem_image_of_mem Prod.snd he
    rw [E.prop.2.1, mem_vertices] at hcol
    rcases hcol with ⟨j,hj,hji⟩|⟨h,_⟩
    · exact (show j = i from (oldEmbedding k).injective hji) ▸ hj
    · unfold rightEdge oldCoordinate at h
      simp only [Prod.snd] at h
      omega
  · intro h
    exact (chooseOption_iff _ hr _).mpr (last_right_picked E h)

theorem readPicks_edges {k n : ℕ} {s : Frontier k} (E : Completion s (n+1)) :
    pickedEdges (readPicks E) = E.val.filter recent := by
  have hl (i j : Slot k) (hi : leftEdge i ∈ E.val) (hj : leftEdge j ∈ E.val) : i = j :=
    (oldEmbedding k).injective
      (congrArg Prod.fst (E.prop.2.2.2.1 hi hj rfl))
  have hr (i j : Slot k) (hi : rightEdge i ∈ E.val) (hj : rightEdge j ∈ E.val) : i = j :=
    (oldEmbedding k).injective
      (congrArg Prod.snd (E.prop.2.2.1 hi hj rfl))
  ext e
  rw [mem_pickedEdges, mem_filter]
  change ((∃ i, chooseOption (fun j => leftEdge j ∈ E.val) = some i ∧ e = leftEdge i) ∨
    (∃ i, chooseOption (fun j => rightEdge j ∈ E.val) = some i ∧ e = rightEdge i)) ↔ _
  simp only [chooseOption_iff _ hl, chooseOption_iff _ hr]
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩) <;>
      exact ⟨hi, by simp [recent, leftEdge, rightEdge, oldCoordinate]⟩
  · rintro ⟨he,hrec⟩
    rcases recent_cases E he hrec with ⟨i,_,rfl⟩|⟨i,_,rfl⟩
    · exact Or.inl ⟨i,he,rfl⟩
    · exact Or.inr ⟨i,he,rfl⟩

theorem pickedEdges_inj {k : ℕ} {s : Frontier k} : Function.Injective (@pickedEdges k s) := by
  intro m m' h
  apply Prod.ext <;> apply Subtype.ext
  · cases hm : m.1.val <;> cases hn : m'.1.val
    · rfl
    · rename_i j
      have hj := (mem_pickedEdges m' (leftEdge j)).mpr (Or.inl ⟨j,hn,rfl⟩)
      rw [← h, mem_pickedEdges, hm] at hj
      rcases hj with ⟨i,hi,_⟩|⟨i,_,he⟩
      · cases hi
      · have hz := congrArg Prod.fst he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.fst] at hz
        omega
    · rename_i j
      have hj := (mem_pickedEdges m (leftEdge j)).mpr (Or.inl ⟨j,hm,rfl⟩)
      rw [h, mem_pickedEdges, hn] at hj
      rcases hj with ⟨i,hi,_⟩|⟨i,_,he⟩
      · cases hi
      · have hz := congrArg Prod.fst he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.fst] at hz
        omega
    · rename_i i j
      have hi := (mem_pickedEdges m (leftEdge i)).mpr (Or.inl ⟨i,hm,rfl⟩)
      rw [h, mem_pickedEdges, hn] at hi
      rcases hi with ⟨l,hl,he⟩|⟨l,_,he⟩
      · cases hl
        have hz := (oldEmbedding k).injective (congrArg Prod.fst he)
        simp [hz]
      · have hz := congrArg Prod.fst he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.fst] at hz
        omega
  · cases hm : m.2.val <;> cases hn : m'.2.val
    · rfl
    · rename_i j
      have hj := (mem_pickedEdges m' (rightEdge j)).mpr (Or.inr ⟨j,hn,rfl⟩)
      rw [← h, mem_pickedEdges, hm] at hj
      rcases hj with ⟨i,_,he⟩|⟨i,hi,_⟩
      · have hz := congrArg Prod.snd he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.snd] at hz
        omega
      · cases hi
    · rename_i j
      have hj := (mem_pickedEdges m (rightEdge j)).mpr (Or.inr ⟨j,hm,rfl⟩)
      rw [h, mem_pickedEdges, hn] at hj
      rcases hj with ⟨i,_,he⟩|⟨i,hi,_⟩
      · have hz := congrArg Prod.snd he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.snd] at hz
        omega
      · cases hi
    · rename_i i j
      have hi := (mem_pickedEdges m (rightEdge i)).mpr (Or.inr ⟨i,hm,rfl⟩)
      rw [h, mem_pickedEdges, hn] at hi
      rcases hi with ⟨l,_,he⟩|⟨l,hl,he⟩
      · have hz := congrArg Prod.snd he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.snd] at hz
        omega
      · cases hl
        have hz := (oldEmbedding k).injective (congrArg Prod.snd he)
        simp [hz]


def shiftCoordinate : ℤ ≃ ℤ where
  toFun x := x-1
  invFun x := x+1
  left_inv x := by dsimp; omega
  right_inv x := by dsimp; omega

def shiftEdge : SquareEdge ≃ SquareEdge := shiftCoordinate.prodCongr shiftCoordinate

theorem mem_consume {k : ℕ} (S : Finset (Slot k)) (r c : Option (Slot k)) (i : Slot k) :
    i ∈ consume S r c ↔ i ∈ S ∧ r ≠ some i ∧ (i ≠ 0 ∨ c = none) := by
  cases r <;> cases c <;> simp [consume, eraseChosen, and_left_comm, and_comm, and_assoc, ne_comm]

theorem drop_some_eq {k : ℕ} (r : Option (Slot k)) {i : Slot k} (hi : i ≠ Fin.last k) :
    dropMandatory r = some (finRotate (k+1) i) ↔ r = some i := by
  cases r with
  | none => simp [dropMandatory]
  | some j =>
    by_cases hj : j = Fin.last k
    · subst j
      simp [dropMandatory, hi.symm]
    · have hh : dropMandatory (some j) = some (finRotate (k+1) j) := by
        simp [dropMandatory,hj]
      rw [hh, Option.some.injEq, Option.some.injEq]
      exact (finRotate (k+1)).injective.eq_iff

theorem zero_kept {k : ℕ} (S T : Finset (Slot k)) (r c : Option (Slot k))
    (hc : selectedOK T c) :
    (0 : Slot k) ∈ consume (compulsoryPart S T) (dropMandatory r) (dropMandatory c) ↔
      c = none := by
  rw [mem_consume, zero_mem_compulsory]
  have hz : dropMandatory r ≠ some (0 : Slot k) := by
    cases r with
    | none => simp [dropMandatory]
    | some i =>
      by_cases hi : i = Fin.last k
      · simp [dropMandatory, hi]
      · rw [show dropMandatory (some i) = some (finRotate (k+1) i) by simp [dropMandatory,hi]]
        simpa only [ne_eq, Option.some.injEq, last_of_rot_zero] using hi
  cases c with
  | none =>
    have ht : Fin.last k ∉ T := fun h => by
      have he := hc.2 h
      cases he
    exact ⟨fun _ => rfl, fun _ => ⟨ht,hz,Or.inr rfl⟩⟩
  | some j =>
    by_cases hj : j = Fin.last k
    · subst j
      have ht := hc.1 _ rfl
      simp [ht]
    · have he : dropMandatory (some j) ≠ (none : Option (Slot k)) := by simp [dropMandatory,hj]
      simp only [hz, true_and, ne_eq, not_true_eq_false, false_or, he, and_false,
        reduceCtorEq]

theorem shifted_kept {k : ℕ} (S T : Finset (Slot k)) (r c : Option (Slot k))
    (i : Slot k) (hi : i ≠ Fin.last k) :
    finRotate (k+1) i ∈ consume (compulsoryPart S T) (dropMandatory r) (dropMandatory c) ↔
      i ∈ S ∧ r ≠ some i := by
  have hz : finRotate (k+1) i ≠ 0 := (last_of_rot_zero i).not.mpr hi
  rw [mem_consume, mem_compulsoryPart]
  simp only [ne_eq, hz, Equiv.symm_apply_apply, not_false_eq_true, not_true_eq_false, false_and, or_false, true_and, true_or, and_true]
  exact and_congr_right fun _ => (drop_some_eq r hi).not

theorem old_shift {k : ℕ} (i : Slot k) (hi : i ≠ Fin.last k) :
    oldCoordinate (finRotate (k+1) i) = shiftCoordinate (oldCoordinate i) := by
  have hh := coe_finRotate_of_ne_last hi
  change -((finRotate (k+1) i).val : ℤ)-1 = -(i.val : ℤ)-1-1
  omega

def cutVertices {k : ℕ} (S : Finset (Slot k)) (r c : Option (Slot k)) (n : ℕ) : Finset ℤ :=
  vertices S (n+1) \ ((r.map oldCoordinate).toFinset ∪ (c.map (fun _ => (0 : ℤ))).toFinset)

theorem mem_cutVertices {k : ℕ} (S : Finset (Slot k)) (r c : Option (Slot k))
    (n : ℕ) (x : ℤ) :
    x ∈ cutVertices S r c n ↔
      ((∃ i ∈ S, oldCoordinate i = x ∧ r ≠ some i) ∨
        (0 ≤ x ∧ x < n+1 ∧ (x ≠ 0 ∨ c = none))) := by
  have ho (i : Slot k) : oldCoordinate i < 0 := by unfold oldCoordinate; omega
  have hr : x ∈ (r.map oldCoordinate).toFinset ↔ ∃ i, r = some i ∧ oldCoordinate i = x := by
    cases r <;> simp [eq_comm]
  have hc : x ∈ (c.map (fun _ => (0 : ℤ))).toFinset ↔ x = 0 ∧ c ≠ none := by
    cases c <;> simp
  rw [cutVertices, mem_sdiff, mem_vertices, mem_union, hr, hc]
  push_cast
  constructor
  · rintro ⟨⟨i,hi,rfl⟩|⟨h₀,hn⟩, h⟩
    · exact Or.inl ⟨i,hi,rfl,fun he => h (Or.inl ⟨i,he,rfl⟩)⟩
    · exact Or.inr ⟨h₀,hn,by tauto⟩
  · rintro (⟨i,hi,rfl,hfree⟩|⟨h₀,hn,hfree⟩)
    · refine ⟨Or.inl ⟨i,hi,rfl⟩,?_⟩
      rintro (⟨j,hj,heq⟩|⟨heq,_⟩)
      · have hij := (oldEmbedding k).injective heq
        exact hfree (hij ▸ hj)
      · have hlt := ho i
        omega
    · refine ⟨Or.inr ⟨h₀,hn⟩,?_⟩
      rintro (⟨j,_,heq⟩|⟨heq,hne⟩)
      · have hlt := ho j
        omega
      · exact hne (hfree.resolve_left (fun h => h heq))

theorem cut_shift {k : ℕ} (S T : Finset (Slot k)) (r c : Option (Slot k))
    (hr : selectedOK S r) (hc : selectedOK T c) (n : ℕ) :
    (cutVertices S r c n).map shiftCoordinate.toEmbedding =
      vertices (consume (compulsoryPart S T) (dropMandatory r) (dropMandatory c)) n := by
  ext x
  simp only [mem_map, Equiv.toEmbedding_apply, mem_cutVertices, mem_vertices]
  constructor
  · rintro ⟨y, (⟨i,hi,rfl,hfree⟩|⟨h₀,hn,hy⟩), rfl⟩
    · have hne : i ≠ Fin.last k := by rintro rfl; exact hfree (hr.2 hi)
      exact Or.inl ⟨_,(shifted_kept S T r c i hne).mpr ⟨hi,hfree⟩,old_shift i hne⟩
    · by_cases h : y = 0
      · subst y
        exact Or.inl ⟨0,(zero_kept S T r c hc).mpr (hy.resolve_left (by simp)),rfl⟩
      · exact Or.inr ⟨by change 0 ≤ y-1; omega,by change y-1 < (n : ℤ); omega⟩
  · rintro (⟨i,hi,rfl⟩|⟨h₀,hn⟩)
    · by_cases hz : i = 0
      · subst i
        exact ⟨0,Or.inr ⟨by omega,by omega,Or.inr ((zero_kept S T r c hc).mp hi)⟩,rfl⟩
      · let j := (finRotate (k+1)).symm i
        have hj : finRotate (k+1) j = i := (finRotate (k+1)).apply_symm_apply i
        have hne : j ≠ Fin.last k := fun h => hz (hj.symm.trans ((last_of_rot_zero j).mpr h))
        rw [← hj] at hi ⊢
        have hh := (shifted_kept S T r c j hne).mp hi
        exact ⟨_,Or.inl ⟨j,hh.1,rfl,hh.2⟩,(old_shift j hne).symm⟩
    · exact ⟨x+1,Or.inr ⟨by omega,by omega,Or.inl (by omega)⟩,by change x+1-1=x; omega⟩

theorem left_cut {k n : ℕ} {s : Frontier k} (m : Picks s) :
    vertices s.val.1 (n+1) \ (pickedEdges m).image Prod.fst =
      cutVertices s.val.1 m.1.val m.2.val n := by
  unfold cutVertices pickedEdges
  cases hr : m.1.val <;> cases hc : m.2.val <;> simp [hr,hc,leftEdge,rightEdge,image_union]

theorem right_cut {k n : ℕ} {s : Frontier k} (m : Picks s) :
    vertices s.val.2 (n+1) \ (pickedEdges m).image Prod.snd =
      cutVertices s.val.2 m.2.val m.1.val n := by
  unfold cutVertices pickedEdges
  cases hr : m.1.val <;> cases hc : m.2.val <;>
    simp [hr,hc,leftEdge,rightEdge,image_union,union_comm]


theorem image_filter_not {α β : Type*} [DecidableEq β] (E : Finset α) (P : α → Prop)
    [DecidablePred P] (f : α → β) (h : (E : Set α).InjOn f) :
    (E.filter fun e => ¬P e).image f = E.image f \ (E.filter P).image f := by
  ext x
  simp only [mem_image, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨e,⟨he,hn⟩,rfl⟩
    refine ⟨⟨e,he,rfl⟩,?_⟩
    rintro ⟨j,⟨hj,hP⟩,heq⟩
    exact hn ((h hj he heq) ▸ hP)
  · rintro ⟨⟨e,he,rfl⟩,hn⟩
    exact ⟨e,⟨he,fun hP => hn ⟨e,⟨he,hP⟩,rfl⟩⟩,rfl⟩

theorem matching_filter {L R : Finset ℤ} {P : SquareEdge → Prop} {E : Finset SquareEdge}
    (h : Matching L R P E) :
    Matching (L \ (E.filter recent).image Prod.fst) (R \ (E.filter recent).image Prod.snd)
      (fun e => P e ∧ ¬ recent e) (E.filter fun e => ¬recent e) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [image_filter_not E recent Prod.fst h.2.2.1, h.1]
  · rw [image_filter_not E recent Prod.snd h.2.2.2.1, h.2.1]
  · intro a ha b hb hab
    exact h.2.2.1 (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab
  · intro a ha b hb hab
    exact h.2.2.2.1 (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab
  · intro e he
    obtain ⟨hm,hn⟩ := mem_filter.mp he
    exact ⟨h.2.2.2.2 e hm, hn⟩

theorem matching_join {L R : Finset ℤ} {P : SquareEdge → Prop} {S T : Finset SquareEdge}
    (hS : Matching (S.image Prod.fst) (S.image Prod.snd)
      (fun e => P e ∧ recent e ∧ e.1 ∈ L ∧ e.2 ∈ R) S)
    (hT : Matching (L \ S.image Prod.fst) (R \ S.image Prod.snd)
      (fun e => P e ∧ ¬recent e) T) :
    Matching L R P (S ∪ T) := by
  have hL : S.image Prod.fst ⊆ L := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (hS.2.2.2.2 e he).2.2.1
  have hR : S.image Prod.snd ⊆ R := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (hS.2.2.2.2 e he).2.2.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [image_union, hT.1, union_sdiff_of_subset hL]
  · rw [image_union, hT.2.1, union_sdiff_of_subset hR]
  · intro a ha b hb he
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hS.2.2.1 ha hb he
    · have h := mem_image_of_mem Prod.fst hb
      rw [hT.1] at h
      exact ((mem_sdiff.mp h).2 (he ▸ mem_image_of_mem _ ha)).elim
    · have h := mem_image_of_mem Prod.fst ha
      rw [hT.1] at h
      exact ((mem_sdiff.mp h).2 (he.symm ▸ mem_image_of_mem _ hb)).elim
    · exact hT.2.2.1 ha hb he
  · intro a ha b hb he
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hS.2.2.2.1 ha hb he
    · have h := mem_image_of_mem Prod.snd hb
      rw [hT.2.1] at h
      exact ((mem_sdiff.mp h).2 (he ▸ mem_image_of_mem _ ha)).elim
    · have h := mem_image_of_mem Prod.snd ha
      rw [hT.2.1] at h
      exact ((mem_sdiff.mp h).2 (he.symm ▸ mem_image_of_mem _ hb)).elim
    · exact hT.2.2.2.1 ha hb he
  · intro e he
    exact (mem_union.mp he).elim (fun h => (hS.2.2.2.2 e h).1)
      (fun h => (hT.2.2.2.2 e h).1)

def transferBoundary {k : ℕ} (s : Frontier k) (m : Picks s) : Frontier k :=
  applyMove (compulsory s) (picksEquiv s m)

theorem left_cut_shift {k n : ℕ} {s : Frontier k} (m : Picks s) :
    ((vertices s.val.1 (n+1) \ (pickedEdges m).image Prod.fst).map shiftCoordinate.toEmbedding) =
      vertices (transferBoundary s m).val.1 n := by
  rw [left_cut]
  exact cut_shift _ _ _ _ m.1.prop m.2.prop n

theorem right_cut_shift {k n : ℕ} {s : Frontier k} (m : Picks s) :
    ((vertices s.val.2 (n+1) \ (pickedEdges m).image Prod.snd).map shiftCoordinate.toEmbedding) =
      vertices (transferBoundary s m).val.2 n := by
  rw [right_cut]
  exact cut_shift _ _ _ _ m.2.prop m.1.prop n

theorem matching_map {L R : Finset ℤ} {P : SquareEdge → Prop} {E : Finset SquareEdge}
    (f : ℤ ≃ ℤ) (h : Matching L R P E) :
    Matching (L.map f.toEmbedding) (R.map f.toEmbedding)
      (fun e => P ((f.symm.prodCongr f.symm) e)) (E.map (f.prodCongr f).toEmbedding) := by
  have hL : (E.map (f.prodCongr f).toEmbedding).image Prod.fst =
      (E.image Prod.fst).map f.toEmbedding := by
    simp only [map_eq_image, image_image, Function.comp_def]
    rfl
  have hR : (E.map (f.prodCongr f).toEmbedding).image Prod.snd =
      (E.image Prod.snd).map f.toEmbedding := by
    simp only [map_eq_image, image_image, Function.comp_def]
    rfl
  refine ⟨hL.trans (congrArg _ h.1),hR.trans (congrArg _ h.2.1),?_,?_,?_⟩
  · intro a ha b hb he
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    have heq : i = j := h.2.2.1 hi hj (f.injective he)
    rw [heq]
  · intro a ha b hb he
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    have heq : i = j := h.2.2.2.1 hi hj (f.injective he)
    rw [heq]
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_map.mp he
    rcases i with ⟨x,y⟩
    simpa [Equiv.prodCongr_apply] using h.2.2.2.2 (x,y) hi

theorem edge_shift_iff (k : ℕ) (e : SquareEdge) :
    edgeAllowed k (shiftEdge e) ↔ edgeAllowed k e ∧ ¬recent e := by
  change ((e.1-1 ≠ e.2-1) ∧ e.1-1 ≤ e.2-1+k+1 ∧ e.2-1 ≤ e.1-1+k+1 ∧
    (0 ≤ e.1-1 ∨ 0 ≤ e.2-1)) ↔ _
  unfold edgeAllowed recent
  omega

noncomputable def decompose {k n : ℕ} (s : Frontier k) (E : Completion s (n+1)) :
    Σ m : Picks s, Completion (transferBoundary s m) n := by
  let m := readPicks E
  refine ⟨m, ⟨(E.val.filter fun e => ¬recent e).map shiftEdge.toEmbedding,?_⟩⟩
  have h := matching_filter E.prop
  rw [← readPicks_edges E] at h
  have hh := matching_map shiftCoordinate h
  rw [left_cut_shift m, right_cut_shift m] at hh
  refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,?_⟩
  intro e he
  have hgood := hh.2.2.2.2 e he
  apply (edge_shift_iff k (shiftEdge.symm e)).mpr at hgood
  rwa [Equiv.apply_symm_apply] at hgood

theorem map_shift_inv (s : Finset ℤ) :
    (s.map shiftCoordinate.toEmbedding).map shiftCoordinate.symm.toEmbedding = s := by
  ext x
  simp [mem_map, Equiv.symm_apply_eq]

theorem map_shiftEdge_inv (s : Finset SquareEdge) :
    (s.map shiftEdge.toEmbedding).map shiftEdge.symm.toEmbedding = s := by
  ext x
  simp [mem_map, Equiv.symm_apply_eq]

theorem map_shiftEdge_inv' (s : Finset SquareEdge) :
    (s.map shiftEdge.symm.toEmbedding).map shiftEdge.toEmbedding = s := by
  ext x
  simp [mem_map, Equiv.apply_eq_iff_eq_symm_apply]

noncomputable def assemble {k n : ℕ} (s : Frontier k)
    (z : Σ m : Picks s, Completion (transferBoundary s m) n) :
    Completion s (n+1) := by
  obtain ⟨m,F⟩ := z
  refine ⟨pickedEdges m ∪ F.val.map shiftEdge.symm.toEmbedding,?_⟩
  let E : Finset SquareEdge := F.val
  have hF : Matching (vertices (transferBoundary s m).val.1 n)
      (vertices (transferBoundary s m).val.2 n) (edgeAllowed k) E := F.prop
  have hh := matching_map shiftCoordinate.symm hF
  rw [← left_cut_shift (n := n) m, ← right_cut_shift (n := n) m, map_shift_inv, map_shift_inv] at hh
  have ht : Matching (vertices s.val.1 (n+1) \ (pickedEdges m).image Prod.fst)
      (vertices s.val.2 (n+1) \ (pickedEdges m).image Prod.snd)
      (fun e => edgeAllowed k e ∧ ¬recent e) (F.val.map shiftEdge.symm.toEmbedding) := by
    refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,?_⟩
    intro e he
    exact (edge_shift_iff k e).mp (hh.2.2.2.2 e he)
  exact matching_join (pickedEdges_good m n) ht


theorem assemble_near {k n : ℕ} {s : Frontier k} (m : Picks s)
    (F : Completion (transferBoundary s m) n) :
    (assemble s ⟨m,F⟩).val.filter recent = pickedEdges m := by
  ext e
  change e ∈ (pickedEdges m ∪ F.val.map shiftEdge.symm.toEmbedding).filter recent ↔ _
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨he,hr⟩
    rcases he with he|he
    · exact he
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp he
      have h := (edge_shift_iff k (shiftEdge.symm j)).mp
        (by rw [Equiv.apply_symm_apply]; exact F.prop.2.2.2.2 j hj)
      exact (h.2 hr).elim
  · intro he
    exact ⟨Or.inl he,(pickedEdges_good m n).2.2.2.2 e he |>.2.1⟩

theorem assemble_far {k n : ℕ} {s : Frontier k} (m : Picks s)
    (F : Completion (transferBoundary s m) n) :
    ((assemble s ⟨m,F⟩).val.filter (fun e => ¬recent e)).map shiftEdge.toEmbedding = F.val := by
  have h : (assemble s ⟨m,F⟩).val.filter (fun e => ¬recent e) =
      F.val.map shiftEdge.symm.toEmbedding := by
    ext e
    change e ∈ (pickedEdges m ∪ F.val.map shiftEdge.symm.toEmbedding).filter (fun e => ¬recent e) ↔ _
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨he, hr⟩
      exact he.resolve_left (fun h => hr ((pickedEdges_good m n).2.2.2.2 e h).2.1)
    · intro he
      refine ⟨Or.inr he,?_⟩
      obtain ⟨j,hj,rfl⟩ := mem_map.mp he
      exact ((edge_shift_iff k (shiftEdge.symm j)).mp
        (by rw [Equiv.apply_symm_apply]; exact F.prop.2.2.2.2 j hj)).2
  rw [h,map_shiftEdge_inv']

-- Splitting the matching at the next row and column records their matches to
-- exposed vertices. Translating the remaining coordinates gives a smaller completion.
noncomputable def completionEquiv {k n : ℕ} (s : Frontier k) :
    Completion s (n+1) ≃ Σ m : Picks s, Completion (transferBoundary s m) n where
  toFun := decompose s
  invFun := assemble s
  left_inv E := by
    apply Subtype.ext
    change pickedEdges (readPicks E) ∪
      (((E.val.filter fun e => ¬recent e).map shiftEdge.toEmbedding).map shiftEdge.symm.toEmbedding) = E.val
    rw [readPicks_edges, map_shiftEdge_inv]
    ext e
    simp only [mem_union, mem_filter]
    tauto
  right_inv z := by
    obtain ⟨m,F⟩ := z
    have h : readPicks (assemble s ⟨m,F⟩) = m :=
      pickedEdges_inj ((readPicks_edges _).trans (assemble_near m F))
    apply Sigma.ext h
    apply (Subtype.heq_iff_coe_eq (by
      intro x
      change Matching (vertices (transferBoundary s (readPicks (assemble s ⟨m,F⟩))).val.1 n)
          (vertices (transferBoundary s (readPicks (assemble s ⟨m,F⟩))).val.2 n) (edgeAllowed k) x ↔
        Matching (vertices (transferBoundary s m).val.1 n) (vertices (transferBoundary s m).val.2 n)
          (edgeAllowed k) x
      rw [h])).mpr
    exact assemble_far m F

theorem completion_zero_empty {k : ℕ} {s : Frontier k} (E : Completion s 0) :
    E.val = ∅ ∧ s = empty k := by
  have he : E.val = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have hL := mem_image_of_mem Prod.fst he
    have hR := mem_image_of_mem Prod.snd he
    rw [E.prop.1,mem_vertices] at hL
    rw [E.prop.2.1,mem_vertices] at hR
    have hsign := (E.prop.2.2.2.2 e he).2.2.2
    rcases hL with ⟨i,hi,hei⟩|⟨hx,hx'⟩
    · rcases hR with ⟨j,hj,hej⟩|⟨hy,hy'⟩
      · unfold oldCoordinate at hei hej
        omega
      · omega
    · omega
  have hrow : s.val.1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hm := (mem_vertices s.val.1 0 (oldCoordinate i)).mpr (Or.inl ⟨i,hi,rfl⟩)
    rw [← E.prop.1,he,image_empty] at hm
    exact notMem_empty _ hm
  have hcol : s.val.2 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hm := (mem_vertices s.val.2 0 (oldCoordinate i)).mpr (Or.inl ⟨i,hi,rfl⟩)
    rw [← E.prop.2.1,he,image_empty] at hm
    exact notMem_empty _ hm
  exact ⟨he,Subtype.ext (Prod.ext hrow hcol)⟩

theorem completion_zero {k : ℕ} (s : Frontier k) :
    Fintype.card (Completion s 0) = if s = empty k then 1 else 0 := by
  by_cases h : s = empty k
  · subst s
    haveI : Unique (Completion (empty k) 0) := {
      default := ⟨∅, by simp [Matching,vertices,empty]⟩
      uniq := fun E => Subtype.ext (completion_zero_empty E).1 }
    simp
  · haveI : IsEmpty (Completion s 0) := ⟨fun E => h (completion_zero_empty E).2⟩
    simp [h]

theorem canonical_eq_empty {k : ℕ} (s : Frontier k) :
    canonical s = canonical (empty k) ↔ s = empty k := by
  have he : (canonical (empty k)).val = empty k := by
    rcases canonical_val (empty k) with h|h <;> exact h
  constructor
  · intro h
    have hval : (canonical s).val = empty k := (congrArg Subtype.val h).trans he
    rcases canonical_val s with h₁|h₂
    · exact h₁.symm.trans hval
    · have h3 := congrArg transpose (h₂.symm.trans hval)
      simpa only [transpose_transpose, show transpose (empty k) = empty k by rfl] using h3
  · rintro rfl
    rfl

def transposeMovesEquiv {k : ℕ} (s : Frontier k) :
    Moves s ≃ Moves (transpose s) where
  toFun := transposeMove
  invFun := transposeMove
  left_inv _ := rfl
  right_inv _ := rfl

theorem canon_move_sum {k : ℕ} (s : Frontier k) (f : Symmetric k → ℤ) :
    (∑ m : Moves s, f (canonical (applyMove s m))) =
      ∑ m : Moves (canonical s).val, f (canonical (applyMove (canonical s).val m)) := by
  let G := fun x : Frontier k => ∑ m : Moves x, f (canonical (applyMove x m))
  change G s = G (canonical s).val
  rcases canonical_val s with h|h
  · rw [h]
  · rw [h]
    unfold G
    apply Fintype.sum_equiv (transposeMovesEquiv s)
    intro m
    change f (canonical (applyMove s m)) = f (canonical (applyMove (transpose s) (transposeMove m)))
    rw [← transpose_applyMove,canonical_transpose]

theorem move_matrix_sum {k : ℕ} (s : Symmetric k) (f : Symmetric k → ℤ) :
    (∑ m : Moves s.val, f (canonical (applyMove s.val m))) =
      ∑ t : Symmetric k, moveMatrix k s t * f t := by
  let g (m : Moves s.val) := canonical (applyMove s.val m)
  change ∑ m : Moves s.val, f (g m) = _
  rw [← Finset.sum_fiberwise' (univ : Finset (Moves s.val)) g f]
  apply sum_congr rfl
  intro t _
  simp only [sum_const, nsmul_eq_mul]
  rfl

theorem count_completion {k : ℕ} (s : Frontier k) (n : ℕ) :
    (Fintype.card (Completion s n) : ℤ) =
      (transition k ^ n) (canonical s) (canonical (empty k)) := by
  induction n generalizing s with
  | zero =>
    rw [completion_zero, pow_zero, Matrix.one_apply]
    simp [canonical_eq_empty]
  | succ n ih =>
    rw [Fintype.card_congr (completionEquiv s),Fintype.card_sigma,Nat.cast_sum]
    simp_rw [ih]
    let f : Symmetric k → ℤ := fun t => (transition k ^ n) t (canonical (empty k))
    change ∑ m : Picks s, f (canonical (transferBoundary s m)) = _
    calc
      _ = ∑ m : Moves (compulsory s), f (canonical (applyMove (compulsory s) m)) :=
        Fintype.sum_equiv (picksEquiv s) _ _ (fun _ => rfl)
      _ = ∑ t : Symmetric k, moveMatrix k (canonical (compulsory s)) t * f t :=
        (canon_move_sum (compulsory s) f).trans (move_matrix_sum _ _)
      _ = (transition k ^ (n+1)) (canonical s) (canonical (empty k)) := by
        rw [pow_succ',Matrix.mul_apply]
        congr 2
        ext t
        change moveMatrix k (canonical (compulsory s)) t * f t =
          moveMatrix k (canonical (compulsory (canonical s).val)) t * f t
        rw [canonical_compulsory]


def BandOK (k n : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, 1 ≤ Int.natAbs ((p i : ℤ) - (i : ℤ)) ∧
    Int.natAbs ((p i : ℤ) - (i : ℤ)) ≤ k+1

theorem empty_vertices {k n : ℕ} (j : ℤ) :
    j ∈ vertices (empty k).val.1 n ↔ 0 ≤ j ∧ j < n := by
  rw [mem_vertices]
  simp [empty]

def permGraph {k n : ℕ} (p : {p // BandOK k n p}) : Completion (empty k) n := by
  let G := (univ : Finset (Fin n)).image fun i : Fin n => ((i : ℤ),(p.val i : ℤ))
  have hg (e : SquareEdge) : e ∈ G ↔ ∃ i : Fin n, e = ((i : ℤ),(p.val i : ℤ)) := by
    simp [G, eq_comm]
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [empty_vertices]
    constructor
    · rintro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨i,rfl⟩ := (hg e).mp he
      have := i.isLt
      omega
    · rintro ⟨hx,hn⟩
      let i : Fin n := ⟨x.toNat,by omega⟩
      exact mem_image.mpr ⟨_,(hg _).mpr ⟨i,rfl⟩,by change (i.val : ℤ) = x; dsimp [i]; omega⟩
  · ext x
    change x ∈ G.image Prod.snd ↔ x ∈ vertices (empty k).val.1 n
    rw [empty_vertices]
    constructor
    · rintro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨i,rfl⟩ := (hg e).mp he
      have := (p.val i).isLt
      omega
    · rintro ⟨hx,hn⟩
      let j : Fin n := ⟨x.toNat,by omega⟩
      let i := p.val.symm j
      refine mem_image.mpr ⟨_,(hg _).mpr ⟨i,rfl⟩,?_⟩
      change (p.val (p.val.symm j) : ℤ) = x
      rw [Equiv.apply_symm_apply]
      change (x.toNat : ℤ) = x
      omega
  · intro a ha b hb hab
    obtain ⟨i,rfl⟩ := (hg _).mp ha
    obtain ⟨j,rfl⟩ := (hg _).mp hb
    have h : i = j := Fin.ext (by change (i.val : ℤ) = j.val at hab; omega)
    rw [h]
  · intro a ha b hb hab
    obtain ⟨i,rfl⟩ := (hg _).mp ha
    obtain ⟨j,rfl⟩ := (hg _).mp hb
    have h : i = j := p.val.injective (Fin.ext (by
      change ((p.val i).val : ℤ) = (p.val j).val at hab
      omega))
    rw [h]
  · intro e he
    obtain ⟨i,rfl⟩ := (hg _).mp he
    have h := p.prop i
    unfold edgeAllowed
    simp only [Prod.fst, Prod.snd]
    omega

theorem permGraph_injective (k n : ℕ) : Function.Injective (@permGraph k n) := by
  intro p q h
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have ep : ((i : ℤ),(p.val i : ℤ)) ∈ (permGraph p).val :=
    mem_image_of_mem (fun j : Fin n => ((j : ℤ),(p.val j : ℤ))) (mem_univ i)
  rw [h] at ep
  change ((i : ℤ),(p.val i : ℤ)) ∈
    (univ : Finset (Fin n)).image (fun j : Fin n => ((j : ℤ),(q.val j : ℤ))) at ep
  obtain ⟨j,_,he⟩ := mem_image.mp ep
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  have heq : j = i := Fin.ext (by change (j.val : ℤ) = i.val at he₁; omega)
  subst j
  exact Fin.ext (by change ((q.val i).val : ℤ) = (p.val i).val at he₂; omega)

theorem permGraph_surjective (k n : ℕ) : Function.Surjective (@permGraph k n) := by
  classical
  intro E
  have row (i : Fin n) : ∃ y : ℤ, ((i : ℤ),y) ∈ E.val := by
    have h : (i : ℤ) ∈ vertices (empty k).val.1 n := (empty_vertices _).mpr
      ⟨by omega,by have := i.isLt; omega⟩
    rw [← E.prop.1] at h
    obtain ⟨⟨x,y⟩,he,hi⟩ := mem_image.mp h
    change x = (i : ℤ) at hi
    subst x
    exact ⟨y,he⟩
  have hc (i : Fin n) : 0 ≤ (row i).choose ∧ (row i).choose < n := by
    have h := mem_image_of_mem Prod.snd (row i).choose_spec
    rw [E.prop.2.1] at h
    exact (empty_vertices _).mp h
  let f (i : Fin n) : Fin n := ⟨(row i).choose.toNat,by have := hc i; omega⟩
  have hf (i : Fin n) : (f i : ℤ) = (row i).choose := by
    have := (hc i).1
    change ((row i).choose.toNat : ℤ) = (row i).choose
    omega
  have hfe (i : Fin n) : ((i : ℤ),(f i : ℤ)) ∈ E.val := by rw [hf]; exact (row i).choose_spec
  have hinj : Function.Injective f := by
    intro i j h
    have he : (f i : ℤ) = (f j : ℤ) := congrArg (fun x : Fin n => (x : ℤ)) h
    have hi := congrArg Prod.fst (E.prop.2.2.2.1 (hfe i) (hfe j) he)
    exact Fin.ext (by change (i.val : ℤ) = j.val at hi; omega)
  let p := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hband : BandOK k n p := by
    intro i
    change 1 ≤ Int.natAbs ((f i : ℤ)-(i : ℤ)) ∧ Int.natAbs ((f i : ℤ)-(i : ℤ)) ≤ k+1
    have h := E.prop.2.2.2.2 _ (hfe i)
    unfold edgeAllowed at h
    simp only [Prod.fst, Prod.snd] at h
    omega
  refine ⟨⟨p,hband⟩, Subtype.ext ?_⟩
  ext e
  change e ∈ (univ : Finset (Fin n)).image (fun i : Fin n => ((i : ℤ),(f i : ℤ))) ↔ e ∈ E.val
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hfe i
  · intro h
    have hx := mem_image_of_mem Prod.fst h
    rw [E.prop.1,empty_vertices] at hx
    let i : Fin n := ⟨e.1.toNat,by omega⟩
    have hi : (i : ℤ) = e.1 := by change (e.1.toNat : ℤ) = e.1; omega
    exact mem_image.mpr ⟨i,mem_univ _,E.prop.2.2.1 (hfe i) h hi⟩

theorem completion_perm_card (k n : ℕ) :
    Fintype.card (Completion (empty k) n) = Fintype.card {p // BandOK k n p} :=
  (Fintype.card_congr (Equiv.ofBijective _ ⟨permGraph_injective k n, permGraph_surjective k n⟩)).symm

end OMA.P_oeis_a259776

open OMA.S_oeis_a259776 OMA.P_oeis_a259776

theorem OMA.solution : type_of% @OMA.S_oeis_a259776.main := by
  classical
  intro k hk
  obtain ⟨k,rfl⟩ : ∃ j : ℕ, k = j+1 := ⟨k-1,by omega⟩
  let e := canonical (empty k)
  have hd : Fintype.card (Symmetric k) = orderA005317 (k+1) := by
    simpa only [orderA005317, add_comm] using card_symmetric k
  have hval (n : ℕ) : (dispPermCount n (k+1) : ℤ) = (transition k ^ n) e e := by
    rw [← count_completion, completion_perm_card]
    congr 1
    unfold dispPermCount
    exact (Fintype.card_of_subtype _ (by intro p; simp [BandOK])).symm
  have h := matrix_sequence_recurrence (transition k) (transition_det_ne_zero k) e e
  rw [hd] at h
  obtain ⟨c,hc,hr⟩ := h
  exact ⟨c,hc,fun n => by simpa only [← hval] using hr n⟩
