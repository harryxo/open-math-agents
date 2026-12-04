import OMAStatements.S_mo_188724
import Mathlib

namespace OMA.P_mo_188724

open OMA.S_mo_188724
open scoped BigOperators

variable {n : ℕ} {r : Fin n → ℕ}

private abbrev Tag (r : Fin n → ℕ) := Option (Σ i : Fin n, Fin (r i))

/-- The all-zero cell and the cells that differ from it in one outcome. -/
private def anchor (r : Fin n → ℕ) : Tag r → Joint n r
  | none => fun _ => 0
  | some k => Function.update (fun i : Fin n => (0 : Fin (r i + 1))) k.1 k.2.succ

private theorem anchor_coordinate (k : Tag r) (i : Fin n) (a : Fin (r i)) :
    anchor r k i = a.succ ↔ k = some ⟨i, a⟩ := by
  cases k with
  | none => simp [anchor, Ne.symm (Fin.succ_ne_zero a)]
  | some k =>
    obtain ⟨j, b⟩ := k
    by_cases h : j = i
    · subst j
      simp [anchor]
    · have hij : i ≠ j := Ne.symm h
      simp [anchor, Function.update_of_ne hij, h, Ne.symm (Fin.succ_ne_zero a)]

private theorem anchor_injective (r : Fin n → ℕ) : Function.Injective (anchor r) := by
  intro k l h
  cases k with
  | none =>
    cases l with
    | none => rfl
    | some l =>
      have hl := (anchor_coordinate (some l) l.1 l.2).2 rfl
      rw [← h] at hl
      have he := (anchor_coordinate (none : Tag r) l.1 l.2).1 hl
      cases he
  | some k =>
    have hk := (anchor_coordinate (some k) k.1 k.2).2 rfl
    rw [h] at hk
    exact ((anchor_coordinate l k.1 k.2).1 hk).symm

private def selects (k : Tag r) (x : Joint n r) : Prop :=
  match k with
  | none => True
  | some a => x a.1 = a.2.succ

/-- Total mass and one marginal coordinate for each nonzero outcome. -/
private noncomputable def moments (r : Fin n → ℕ) : (Joint n r → ℝ) →ₗ[ℝ] (Tag r → ℝ) := by
  classical
  exact LinearMap.pi fun k => ∑ x : Joint n r, if selects k x then LinearMap.proj x else 0

open scoped Classical in
private theorem moments_apply (p : Joint n r → ℝ) (k : Tag r) :
    moments r p k = ∑ x : Joint n r, if selects k x then p x else 0 := by
  classical
  simp only [moments, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl

private theorem moments_none (p : Joint n r → ℝ) :
    moments r p none = ∑ x, p x := by
  classical
  simp [moments_apply, selects]

private theorem moments_some (p : Joint n r → ℝ) (i : Fin n) (a : Fin (r i)) :
    moments r p (some ⟨i, a⟩) = marginal p i a.succ := by
  classical
  rw [moments_apply, marginal]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x i = a.succ <;> simp [selects, hx]

/-- Put a specified mass at each anchor cell. -/
private noncomputable def atoms (q : Tag r → ℝ) : Joint n r → ℝ := by
  classical
  exact fun x => ∑ k : Tag r, if x = anchor r k then q k else 0

private theorem atoms_anchor (q : Tag r → ℝ) (k : Tag r) :
    atoms q (anchor r k) = q k := by
  classical
  simp [atoms, (anchor_injective r).eq_iff]

open scoped Classical in
private theorem moments_atoms (q : Tag r → ℝ) (k : Tag r) :
    moments r (atoms q) k = ∑ j : Tag r, if selects k (anchor r j) then q j else 0 := by
  classical
  rw [moments_apply]
  simp only [atoms, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    (∑ x : Joint n r, if selects k x then (if x = anchor r j then q j else 0) else 0) =
        ∑ x : Joint n r, if x = anchor r j then
          (if selects k (anchor r j) then q j else 0) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = anchor r j
      · subst x
        simp
      · by_cases hs : selects k x <;> simp [hx, hs]
    _ = _ := by simp

private theorem moments_atoms_none (q : Tag r → ℝ) :
    moments r (atoms q) none = ∑ j, q j := by
  classical
  simp [moments_atoms, selects]

private theorem moments_atoms_some (q : Tag r → ℝ) (a : Σ i : Fin n, Fin (r i)) :
    moments r (atoms q) (some a) = q (some a) := by
  classical
  obtain ⟨i, b⟩ := a
  simp [moments_atoms, selects, anchor_coordinate]

private theorem moments_surjective (r : Fin n → ℕ) : Function.Surjective (moments r) := by
  intro q
  let w : Tag r → ℝ
    | none => q none - ∑ i : Σ j : Fin n, Fin (r j), q (some i)
    | some i => q (some i)
  refine ⟨atoms w, funext fun k => ?_⟩
  cases k with
  | none => rw [moments_atoms_none, Fintype.sum_option]; simp [w]
  | some k => rw [moments_atoms_some]

private theorem moments_injective_on_anchors (v : Joint n r → ℝ)
    (hv : ∀ x, (∀ k, x ≠ anchor r k) → v x = 0) (hz : moments r v = 0) : v = 0 := by
  classical
  let q : Tag r → ℝ := fun k => v (anchor r k)
  have hrepr : v = atoms q := by
    funext x
    by_cases hx : ∃ k, x = anchor r k
    · obtain ⟨k, rfl⟩ := hx
      rw [atoms_anchor]
    · have hn : ∀ k, x ≠ anchor r k := fun k h => hx ⟨k, h⟩
      simp [hv x hn, atoms, hn]
  rw [hrepr] at hz
  have hs (a : Σ i : Fin n, Fin (r i)) : q (some a) = 0 := by
    simpa [moments_atoms_some] using congrFun hz (some a)
  have hn : q none = 0 := by
    simpa [moments_atoms_none, Fintype.sum_option, hs] using congrFun hz none
  have hq (k : Tag r) : q k = 0 := by cases k <;> simp [hn, hs]
  rw [hrepr]
  funext x
  simp [atoms, hq]

private theorem sum_marginal (p : Joint n r → ℝ) (i : Fin n) :
    (∑ a, marginal p i a) = ∑ x, p x := by
  classical
  simp only [marginal]
  rw [Finset.sum_comm]
  simp

private theorem marginal_product (f : ∀ i : Fin n, Fin (r i + 1) → ℝ)
    (hf : ∀ i, ∑ a, f i a = 1) (i : Fin n) (a : Fin (r i + 1)) :
    marginal (fun x => ∏ j, f j (x j)) i a = f i a := by
  classical
  let g := Function.update f i (fun b => if b = a then f i b else 0)
  have hprod (x : Joint n r) :
      (∏ j, g j (x j)) = if x i = a then (∏ j, f j (x j)) else 0 := by
    by_cases h : x i = a
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [g, h]
      · simp [g, Function.update_of_ne hj]
    · rw [if_neg h]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [g, h]
  have hother : ∀ j ∈ Finset.univ.erase i, (∑ b, g j b) = 1 := by
    intro j hj
    simpa [g, Function.update_of_ne (Finset.ne_of_mem_erase hj)] using hf j
  simp only [marginal, ← hprod]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Finset.prod_eq_one hother, mul_one]
  simp [g]

private theorem moments_eq_marginals {p q : Joint n r → ℝ} (h : moments r p = moments r q)
    (i : Fin n) (a : Fin (r i + 1)) : marginal p i a = marginal q i a := by
  have ht : (∑ x, p x) = ∑ x, q x := by
    simpa [moments_none] using congrFun h none
  have hs (b : Fin (r i)) : marginal p i b.succ = marginal q i b.succ := by
    simpa only [moments_some] using congrFun h (some ⟨i, b⟩)
  refine Fin.cases ?_ hs a
  have he := (sum_marginal p i).trans (ht.trans (sum_marginal q i).symm)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at he
  simpa only [hs, add_right_cancel_iff] using he

private noncomputable def cells (r : Fin n → ℕ) : Finset (Joint n r) := by
  classical
  exact (Finset.univ.map ⟨anchor r, anchor_injective r⟩)ᶜ

private theorem card_cells (r : Fin n → ℕ) :
    (cells r).card = (∏ i, (r i + 1)) - (1 + ∑ i, r i) := by
  classical
  rw [cells, Finset.card_compl, Finset.card_map, Finset.card_univ]
  simp [Fintype.card_pi, Fintype.card_sigma, Nat.add_comm]

private theorem cells_suffice (r : Fin n → ℕ) : Sufficient (cells r) := by
  intro p _ hp h
  let q : Joint n r → ℝ := fun x => ∏ i, marginal p i (x i)
  have hm (i : Fin n) (a : Fin (r i + 1)) : marginal q i a = marginal p i a :=
    marginal_product (marginal p) (fun j => (sum_marginal p j).trans hp) i a
  have hq : (∑ x, q x) = 1 := by
    rw [show (∑ x, q x) = ∏ i, ∑ a, marginal p i a from (Fintype.prod_sum _).symm]
    simp [sum_marginal, hp]
  have hmom : moments r p = moments r q := by
    funext k
    cases k with
    | none => simp [moments_none, hp, hq]
    | some k => rw [moments_some, moments_some, hm]
  have hz : moments r (p - q) = 0 := by rw [map_sub, hmom, sub_self]
  have hz' := moments_injective_on_anchors (p - q) (fun x hx => by
    have hx' : x ∈ cells r := by
      classical
      simp only [cells, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, not_exists]
      exact fun k hk => hx k hk.symm
    exact sub_eq_zero.mpr (h x hx')) hz
  intro x
  exact sub_eq_zero.mp (congrFun hz' x)

/-- A perturbation in the kernel of the moments can be scaled to a probability table. -/
private theorem sufficient_detects_kernel (T : Finset (Joint n r)) (hT : Sufficient T)
    (v : Joint n r → ℝ) (hv : moments r v = 0) (hTv : ∀ x ∈ T, v x = 0) : v = 0 := by
  classical
  let f (i : Fin n) (_ : Fin (r i + 1)) : ℝ := ((r i : ℝ) + 1)⁻¹
  have hf (i : Fin n) : (∑ a, f i a) = 1 := by
    simp [f, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      ne_of_gt (show 0 < (r i : ℝ) + 1 by positivity)]
  let c : ℝ := ∏ i, ((r i : ℝ) + 1)⁻¹
  let u : Joint n r → ℝ := fun x => ∏ i, f i (x i)
  have hc : 0 < c := by
    dsimp [c]
    exact Finset.prod_pos fun i _ => by positivity
  have hu (x : Joint n r) : u x = c := rfl
  have husum : (∑ x, u x) = 1 := by
    rw [show (∑ x, u x) = ∏ i, ∑ a, f i a from (Fintype.prod_sum f).symm]
    simp [hf]
  let B : ℝ := ∑ x, |v x|
  have hB : 0 < B + 1 := by
    have : 0 ≤ B := Finset.sum_nonneg fun x _ => abs_nonneg (v x)
    linarith
  let e := c / (B + 1)
  have he : 0 < e := div_pos hc hB
  let p : Joint n r → ℝ := u + e • v
  have hp (x : Joint n r) : 0 ≤ p x := by
    have hx : |v x| ≤ B :=
      Finset.single_le_sum (fun y _ => abs_nonneg (v y)) (Finset.mem_univ x)
    have hb : -(B + 1) ≤ v x := by linarith [neg_abs_le (v x)]
    have hmul := mul_le_mul_of_nonneg_left hb he.le
    have heq : e * (B + 1) = c := div_mul_cancel₀ c hB.ne'
    change 0 ≤ u x + e * v x
    rw [hu x]
    calc
      0 = c + e * -(B + 1) := by rw [mul_neg, heq, add_neg_cancel]
      _ ≤ c + e * v x := by simpa only [add_comm] using add_le_add_left hmul c
  have hmom : moments r p = moments r u := by
    simp [p, map_add, map_smul, hv]
  have hpsum : (∑ x, p x) = 1 := by
    simpa only [moments_none, husum] using congrFun hmom none
  have hprod (x : Joint n r) : (∏ i, marginal p i (x i)) = u x := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [moments_eq_marginals hmom, show marginal u i (x i) = f i (x i)
      from marginal_product f hf i (x i)]
  have heq := hT p hp hpsum (fun x hx => by
    rw [hprod]
    change u x + e * v x = u x
    rw [hTv x hx, mul_zero, add_zero])
  funext x
  have hx := heq x
  rw [hprod] at hx
  change u x + e * v x = u x at hx
  have hz : e * v x = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left he.ne'

private theorem cells_minimal (r : Fin n → ℕ) (T : Finset (Joint n r))
    (hT : Sufficient T) : (cells r).card ≤ T.card := by
  classical
  let R : (moments r).ker →ₗ[ℝ] (T → ℝ) :=
    LinearMap.pi fun x : T => (LinearMap.proj x.val).comp (moments r).ker.subtype
  have hinj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    exact sufficient_detects_kernel T hT v.val (LinearMap.mem_ker.mp v.property)
      (fun x hx => congrFun hv ⟨x, hx⟩)
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hdim
  have h := (moments r).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (moments_surjective r), finrank_top,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
  simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin, Fintype.card_pi] at h
  rw [card_cells]
  omega

end OMA.P_mo_188724

theorem OMA.solution : type_of% @OMA.S_mo_188724.main := by
  intro n _ r
  exact ⟨OMA.P_mo_188724.cells r, OMA.P_mo_188724.cells_suffice r,
    OMA.P_mo_188724.card_cells r, OMA.P_mo_188724.cells_minimal r⟩
