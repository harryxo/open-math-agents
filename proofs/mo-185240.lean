import OMAStatements.S_mo_185240
import Mathlib

namespace OMA.P_mo_185240

open Finset

noncomputable def w (r s : ℕ) : ℚ := 1 / ((r + s).choose s : ℚ)

lemma choose_pos' (r s : ℕ) : (0 : ℚ) < ((r + s).choose s : ℚ) := by
  exact_mod_cast Nat.choose_pos (by omega)

lemma w_le_one (r s : ℕ) : w r s ≤ 1 := by
  unfold w
  have h1 : (1 : ℚ) ≤ ((r + s).choose s : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [div_le_one (by linarith)]
  exact h1

lemma w_nonneg (r s : ℕ) : 0 ≤ w r s := by
  unfold w
  have := choose_pos' r s
  positivity

lemma w_succ (r t : ℕ) :
    ((t + 1 : ℕ) : ℚ) * w r t = ((r + (t + 1) : ℕ) : ℚ) * w r (t + 1) := by
  unfold w
  have h := Nat.add_one_mul_choose_eq (r + t) t
  have h1 := choose_pos' r t
  have h2 := choose_pos' r (t + 1)
  have h' : ((r + t + 1 : ℕ) : ℚ) * ((r + t).choose t : ℚ) =
      ((r + (t + 1)).choose (t + 1) : ℚ) * ((t + 1 : ℕ) : ℚ) := by
    have e : r + (t + 1) = r + t + 1 := by omega
    rw [e]
    exact_mod_cast h
  rw [mul_one_div, mul_one_div, div_eq_div_iff h1.ne' h2.ne']
  push_cast at h' ⊢
  linarith

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

lemma small_case (I : Finset ι) (R S : ι → Finset α)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (R i ∩ S j).Nonempty)
    (i : ι) (hi : i ∈ I) (h : R i = ∅ ∨ S i = ∅) :
    ∑ j ∈ I, w (R j).card (S j).card ≤ 1 := by
  have hsub : I ⊆ {i} := by
    intro j hj
    rw [mem_singleton]
    by_contra hne
    rcases h with h | h
    · obtain ⟨y, hy⟩ := hcross i hi j hj (Ne.symm hne)
      rw [h] at hy
      simp at hy
    · obtain ⟨y, hy⟩ := hcross j hj i hi hne
      rw [h] at hy
      simp at hy
  calc ∑ j ∈ I, w (R j).card (S j).card ≤ ∑ j ∈ ({i} : Finset ι), w (R j).card (S j).card :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => w_nonneg _ _)
    _ = w (R i).card (S i).card := by rw [sum_singleton]
    _ ≤ 1 := w_le_one _ _

lemma per_i (U R S : Finset α) (m : ℕ) (hU : U.card = m + 1) (hR : R ⊆ U) (hS : S ⊆ U)
    (hd : Disjoint R S) (hSne : S.Nonempty) :
    ∑ x ∈ U, (if x ∉ R then w R.card (S.erase x).card else 0) =
      ((m + 1 : ℕ) : ℚ) * w R.card S.card := by
  rw [← sum_filter]
  have hf : U.filter (fun x => x ∉ R) = U \ R := by
    ext x; simp [mem_sdiff]
  rw [hf, ← sum_filter_add_sum_filter_not (U \ R) (fun x => x ∈ S)]
  have hA : (U \ R).filter (fun x => x ∈ S) = S := by
    ext x
    simp only [mem_filter, mem_sdiff]
    constructor
    · intro h; exact h.2
    · intro h
      exact ⟨⟨hS h, fun hr => Finset.disjoint_left.mp hd hr h⟩, h⟩
  have hB : (U \ R).filter (fun x => x ∉ S) = U \ (R ∪ S) := by
    ext x
    simp only [mem_filter, mem_sdiff, mem_union]
    tauto
  rw [hA, hB]
  obtain ⟨t, ht⟩ : ∃ t, S.card = t + 1 := ⟨S.card - 1, by
    have := hSne.card_pos; omega⟩
  have e1 : ∑ x ∈ S, w R.card (S.erase x).card = ∑ x ∈ S, w R.card t := by
    apply sum_congr rfl
    intro x hx
    rw [card_erase_of_mem hx, ht]
    rfl
  have e2 : ∑ x ∈ U \ (R ∪ S), w R.card (S.erase x).card =
      ∑ x ∈ U \ (R ∪ S), w R.card S.card := by
    apply sum_congr rfl
    intro x hx
    rw [mem_sdiff, mem_union, not_or] at hx
    rw [erase_eq_of_notMem hx.2.2]
  rw [e1, e2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcardRS : (R ∪ S).card = R.card + S.card := card_union_of_disjoint hd
  have hsd : (U \ (R ∪ S)).card + (R ∪ S).card = U.card :=
    card_sdiff_add_card_eq_card (union_subset hR hS)
  have key := w_succ R.card t
  rw [ht]
  rw [ht] at hcardRS
  have hc : ((U \ (R ∪ S)).card : ℚ) = ((m + 1 : ℕ) : ℚ) - ((R.card + (t + 1) : ℕ) : ℚ) := by
    have : (U \ (R ∪ S)).card + (R.card + (t + 1)) = m + 1 := by omega
    rw [eq_sub_iff_add_eq]
    exact_mod_cast this
  rw [hc, key]
  ring

theorem key : ∀ (k : ℕ) (U : Finset α), U.card = k → ∀ (I : Finset ι) (R S : ι → Finset α),
    (∀ i ∈ I, R i ⊆ U ∧ S i ⊆ U) → (∀ i ∈ I, Disjoint (R i) (S i)) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (R i ∩ S j).Nonempty) →
    ∑ i ∈ I, w (R i).card (S i).card ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro U hU I R S hsub hdisj hcross
    rcases I.eq_empty_or_nonempty with hI | ⟨i, hi⟩
    · simp [hI]
    · have hU' : U = ∅ := card_eq_zero.mp hU
      refine small_case I R S hcross i hi (Or.inr ?_)
      have := (hsub i hi).2
      rw [hU'] at this
      exact subset_empty.mp this
  | succ m ih =>
    intro U hU I R S hsub hdisj hcross
    by_cases hex : ∃ i ∈ I, R i = ∅ ∨ S i = ∅
    · obtain ⟨i, hi, h⟩ := hex
      exact small_case I R S hcross i hi h
    push_neg at hex
    have hx : ∀ x ∈ U, ∑ i ∈ I.filter (fun i => x ∉ R i),
        w (R i).card ((S i).erase x).card ≤ 1 := by
      intro x hxU
      have h1 := ih (U.erase x) (by rw [card_erase_of_mem hxU, hU]; rfl)
        (I.filter (fun i => x ∉ R i)) R (fun i => (S i).erase x)
        (by
          intro i hi
          rw [mem_filter] at hi
          refine ⟨?_, erase_subset_erase x (hsub i hi.1).2⟩
          intro y hy
          rw [mem_erase]
          exact ⟨fun hyx => hi.2 (hyx ▸ hy), (hsub i hi.1).1 hy⟩)
        (by
          intro i hi
          rw [mem_filter] at hi
          exact Disjoint.mono_right (erase_subset _ _) (hdisj i hi.1))
        (by
          intro i hi j hj hij
          rw [mem_filter] at hi hj
          obtain ⟨y, hy⟩ := hcross i hi.1 j hj.1 hij
          rw [mem_inter] at hy
          refine ⟨y, ?_⟩
          rw [mem_inter, mem_erase]
          exact ⟨hy.1, fun hyx => hi.2 (hyx ▸ hy.1), hy.2⟩)
      exact h1
    have hsum : ∑ x ∈ U, ∑ i ∈ I.filter (fun i => x ∉ R i),
        w (R i).card ((S i).erase x).card ≤ ∑ x ∈ U, (1 : ℚ) := sum_le_sum hx
    simp only [sum_filter] at hsum
    rw [sum_comm] at hsum
    have hper : ∀ i ∈ I, ∑ x ∈ U, (if x ∉ R i then w (R i).card ((S i).erase x).card else 0) =
        ((m + 1 : ℕ) : ℚ) * w (R i).card (S i).card := by
      intro i hi
      exact per_i U (R i) (S i) m hU (hsub i hi).1 (hsub i hi).2 (hdisj i hi)
        (by
          have h := (hex i hi).2
          first
          | exact h
          | exact nonempty_iff_ne_empty.mpr h)
    rw [sum_congr rfl hper, ← mul_sum, sum_const, hU, nsmul_eq_mul, mul_one] at hsum
    have hpos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
    push_cast at hsum hpos
    nlinarith

end OMA.P_mo_185240

theorem OMA.solution : type_of% @OMA.S_mo_185240.main := by
  intro n I _ R S hdisj hcross
  classical
  exact OMA.P_mo_185240.key _ (Finset.univ : Finset (Fin n)) rfl Finset.univ R S
    (fun i _ => ⟨Finset.subset_univ _, Finset.subset_univ _⟩)
    (fun i _ => hdisj i) (fun i _ j _ hij => hcross i j hij)
