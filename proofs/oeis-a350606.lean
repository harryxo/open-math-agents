import OMAStatements.S_oeis_a350606
import Mathlib

namespace OMA.P_oeis_a350606

open OMA.S_oeis_a350606
open Filter Topology

private def multiplier (b : Bool) : ℕ := if b then 3 else 2

private def evaluate : List Bool → ℕ → ℕ
  | [], x => x
  | b :: w, x => evaluate w (multiplier b * x + 1)

private def slope : List Bool → ℝ
  | [] => 1
  | b :: w => multiplier b * slope w

private def offset : List Bool → ℝ
  | [] => 0
  | _ :: w => slope w + offset w

private def threes : List Bool → ℕ
  | [] => 0
  | b :: w => threes w + if b then 1 else 0

private lemma evaluate_affine (w : List Bool) (x : ℕ) :
    (evaluate w x : ℝ) = slope w * x + offset w := by
  induction w generalizing x with
  | nil => simp [evaluate, slope, offset]
  | cons b w ih =>
    rw [evaluate, ih]
    push_cast
    simp only [slope, offset]
    ring

private lemma slope_formula (w : List Bool) :
    slope w = 2 ^ w.length * (3 / 2) ^ threes w := by
  induction w with
  | nil => norm_num [slope, threes]
  | cons b w ih =>
    cases b <;> simp [slope, threes, multiplier, ih, pow_succ] <;> ring

private lemma slope_pos (w : List Bool) : 0 < slope w := by
  rw [slope_formula]
  positivity

private lemma offset_bounds (w : List Bool) :
    slope w / 2 ≤ offset w + 3 / 4 ∧ offset w + 3 / 4 ≤ slope w := by
  induction w with
  | nil => norm_num [slope, offset]
  | cons b w ih =>
    have hp := slope_pos w
    cases b <;> simp only [slope, offset, multiplier, Bool.false_eq_true,
      if_false, if_true, Nat.cast_ofNat] <;> constructor <;> linarith [ih.1, ih.2]

-- At a fixed slope, the offset bounds distinguish the two possible first letters.
private lemma affine_injective (u v : List Bool) (hA : slope u = slope v)
    (hB : offset u = offset v) (hl : u.length = v.length) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      have hu := offset_bounds u
      have hv := offset_bounds v
      have hp := slope_pos u
      cases a <;> cases b <;>
        simp only [slope, offset, multiplier, Bool.false_eq_true, if_true, if_false,
          Nat.cast_ofNat] at hA hB
      · exact congrArg (List.cons false) (ih v (by linarith) (by linarith) (by simpa using hl))
      · exfalso
        linarith [hu.1, hv.2]
      · exfalso
        linarith [hu.2, hv.1, slope_pos v]
      · exact congrArg (List.cons true) (ih v (by linarith) (by linarith) (by simpa using hl))

private lemma slope_gap (u v : List Bool) (hl : u.length = v.length)
    (h : threes u < threes v) : 3 * slope u ≤ 2 * slope v := by
  have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)
    (Nat.succ_le_of_lt h)
  rw [pow_succ] at hh
  rw [slope_formula, slope_formula, hl]
  nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 2 ^ v.length)]

private lemma same_length_injective (u v : List Bool) (hl : u.length = v.length)
    (he : evaluate u 1 = evaluate v 1) : u = v := by
  have h : slope u + offset u = slope v + offset v := by
    simpa only [evaluate_affine, Nat.cast_one, mul_one] using
      congrArg (fun n : ℕ => (n : ℝ)) he
  have hu := offset_bounds u
  have hv := offset_bounds v
  have hpu := slope_pos u
  have hpv := slope_pos v
  -- Different slopes at the same length give disjoint intervals of values at 1.
  have ht : threes u = threes v := by
    rcases lt_trichotomy (threes u) (threes v) with hlt | heq | hgt
    · exfalso
      linarith [slope_gap u v hl hlt, hu.2, hv.1]
    · exact heq
    · exfalso
      linarith [slope_gap v u hl.symm hgt, hv.2, hu.1]
  have hA : slope u = slope v := by rw [slope_formula, slope_formula, hl, ht]
  exact affine_injective u v hA (by linarith) hl

private lemma evaluate_mem (w : List Bool) : ∀ n x, x ∈ row n →
    evaluate w x ∈ row (n + w.length) := by
  induction w with
  | nil => simp [evaluate]
  | cons b w ih =>
    intro n x hx
    have hy : multiplier b * x + 1 ∈ row (n + 1) := by
      cases b
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun x => 2 * x + 1) hx))
      · exact Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun x => 3 * x + 1) hx)
    simpa only [evaluate, List.length_cons, Nat.add_assoc, Nat.add_comm 1 w.length] using
      ih (n + 1) _ hy

private lemma row_lower (n : ℕ) : 2 ^ n ≤ (row n).card := by
  let f : (Fin n → Bool) → ℕ := fun t => evaluate (List.ofFn t) 1
  have hf : Function.Injective f := by
    intro u v h
    exact List.ofFn_injective (same_length_injective _ _ (by simp) h)
  have hm : (Finset.univ.image f) ⊆ row n := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    simpa [f] using evaluate_mem (List.ofFn t) 0 1 (by simp [row])
  simpa [Finset.card_image_of_injective _ hf, Fintype.card_fun] using Finset.card_le_card hm

private lemma row_mono_step (n : ℕ) : row n ⊆ row (n + 1) := by
  intro x hx
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun x : ℕ => x) hx))

private lemma row_subset (n : ℕ) : row (n + 1) ⊆
    insert 1 ((row n).image (fun x => 2 * x + 1) ∪ (row n).image (fun x => 3 * x + 1)) := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    intro x hx
    rw [row] at hx
    simp only [Finset.mem_union, Finset.image_id'] at hx
    rcases hx with (h | h) | h
    · have h' := ih h
      simp only [Finset.mem_insert, Finset.mem_union] at h' ⊢
      rcases h' with rfl | h' | h'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Finset.image_subset_image (row_mono_step n) h'))
      · exact Or.inr (Or.inr (Finset.image_subset_image (row_mono_step n) h'))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h)

private lemma row_upper_step (n : ℕ) : (row (n + 1)).card ≤ 2 * (row n).card + 1 := by
  have h := Finset.card_le_card (row_subset n)
  have h' := Finset.card_insert_le (s := (row n).image (fun x => 2 * x + 1) ∪
    (row n).image (fun x => 3 * x + 1)) (a := 1)
  have h'' := Finset.card_union_le ((row n).image (fun x => 2 * x + 1))
    ((row n).image (fun x => 3 * x + 1))
  have hf := Finset.card_image_le (s := row n) (f := fun x => 2 * x + 1)
  have hg := Finset.card_image_le (s := row n) (f := fun x => 3 * x + 1)
  omega

lemma limit_exists : ∃ k : ℝ, 0 < k ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / (k * (2 : ℝ) ^ n)) atTop (𝓝 1) := by
  let q (n : ℕ) : ℝ := ((a n : ℝ) + 1) / 2 ^ n
  have hstep (n : ℕ) : a (n + 1) ≤ 2 * a n + 1 := row_upper_step (n + 1)
  have hanti : Antitone q := by
    apply antitone_nat_of_succ_le
    intro n
    have hn := hstep n
    dsimp [q]
    rw [pow_succ, mul_comm ((2 : ℝ) ^ n) 2, ← div_div]
    apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ n)).2
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show a (n + 1) + 1 ≤ (a n + 1) * 2 by omega)
  have hlower (n : ℕ) : 2 ≤ q n := by
    apply (le_div_iff₀ (by positivity)).2
    have h : (2 : ℝ) ^ (n + 1) ≤ (a n : ℝ) := by
      exact_mod_cast row_lower (n + 1)
    rw [pow_succ] at h
    linarith
  let k : ℝ := ⨅ n, q n
  have hb : BddBelow (Set.range q) := ⟨2, by rintro _ ⟨n, rfl⟩; exact hlower n⟩
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) (le_ciInf hlower)
  have hq : Tendsto q atTop (𝓝 k) := tendsto_atTop_ciInf hanti hb
  have hz : Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1))
  have ha : Tendsto (fun n : ℕ => (a n : ℝ) / 2 ^ n) atTop (𝓝 k) := by
    simpa only [q, add_div, add_sub_cancel_right, sub_zero] using hq.sub hz
  refine ⟨k, hk, ?_⟩
  simpa [div_div, mul_comm, hk.ne'] using ha.div_const k

end OMA.P_oeis_a350606

theorem OMA.solution : type_of% @OMA.S_oeis_a350606.main := by
  exact OMA.P_oeis_a350606.limit_exists
