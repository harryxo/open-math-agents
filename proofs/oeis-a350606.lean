import OMAStatements.S_oeis_a350606
import Mathlib

namespace OMA.P_oeis_a350606

open OMA.S_oeis_a350606 Filter Topology

/-- The slope and intercept of the word, with the first instruction applied first. -/
private def affine : List Bool → ℕ × ℕ
  | [] => (1, 0)
  | c :: w => ((if c then 3 else 2) * (affine w).1, (affine w).1 + (affine w).2)

private def value (w : List Bool) (x : ℕ) : ℕ := (affine w).1 * x + (affine w).2

private theorem bounds (w : List Bool) :
    0 < (affine w).1 ∧ (affine w).1 ≤ 2 * (affine w).2 + 1 ∧
      (affine w).2 + 1 ≤ (affine w).1 := by
  induction w with
  | nil => decide
  | cons c w ih =>
    rcases ih with ⟨hpos, hlo, hhi⟩
    cases c <;> simp only [affine, Bool.false_eq_true, if_false, if_true] <;> omega

/-- The intercept ranges for words starting with the two different maps are disjoint
when the slopes agree. -/
private theorem affine_injective : Function.Injective affine := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons d v =>
      have hp := (bounds v).1
      have hs := congrArg Prod.fst h
      cases d <;> simp only [affine, Bool.false_eq_true, if_false, if_true] at hs <;> omega
  | cons c u ih =>
    intro v h
    cases v with
    | nil =>
      have hp := (bounds u).1
      have hs := congrArg Prod.fst h
      cases c <;> simp only [affine, Bool.false_eq_true, if_false, if_true] at hs <;> omega
    | cons d v =>
      have hs := congrArg Prod.fst h
      have hb := congrArg Prod.snd h
      obtain ⟨hup, hul, huh⟩ := bounds u
      obtain ⟨hvp, hvl, hvh⟩ := bounds v
      cases c <;> cases d <;>
        simp only [affine, Bool.false_eq_true, if_false, if_true] at hs hb
      · exact congrArg (List.cons false) (ih (Prod.ext (by omega) (by omega)))
      · omega
      · omega
      · exact congrArg (List.cons true) (ih (Prod.ext (by omega) (by omega)))

private theorem scale (w : List Bool) :
    ((affine w).1 : ℚ) = (2 : ℚ) ^ w.length * (3 / 2 : ℚ) ^ (w.count true) := by
  induction w with
  | nil => norm_num [affine]
  | cons c w ih =>
    cases c <;>
      simp [affine, ih, pow_succ] <;> ring

private theorem scale_gap {u v : List Bool} (hl : u.length = v.length)
    (hc : u.count true < v.count true) : 3 * (affine u).1 ≤ 2 * (affine v).1 := by
  have hpow : (3 / 2 : ℚ) ^ (u.count true + 1) ≤ (3 / 2 : ℚ) ^ v.count true :=
    pow_le_pow_right₀ (by norm_num) hc
  have hm := mul_le_mul_of_nonneg_left hpow (show (0 : ℚ) ≤ 2 ^ v.length by positivity)
  have hq : (3 / 2 : ℚ) * ((affine u).1 : ℚ) ≤ (affine v).1 := by
    rw [scale, scale, hl]
    calc
      (3 / 2 : ℚ) * (2 ^ v.length * (3 / 2) ^ u.count true) =
          2 ^ v.length * (3 / 2) ^ (u.count true + 1) := by
        rw [pow_succ]
        ring
      _ ≤ _ := hm
  have : (3 : ℚ) * ((affine u).1 : ℚ) ≤ 2 * ((affine v).1 : ℚ) := by linarith
  exact_mod_cast this

/-- At a fixed word length, different slopes give disjoint ranges of values at one. -/
private theorem value_injective {u v : List Bool} (hl : u.length = v.length)
    (he : value u 1 = value v 1) : u = v := by
  obtain ⟨hu0, hu1, hu2⟩ := bounds u
  obtain ⟨hv0, hv1, hv2⟩ := bounds v
  simp only [value, mul_one] at he
  have hc : u.count true = v.count true := by
    rcases lt_trichotomy (u.count true) (v.count true) with h | h | h
    · have := scale_gap hl h
      omega
    · exact h
    · have := scale_gap hl.symm h
      omega
  have hs : (affine u).1 = (affine v).1 := by
    exact_mod_cast (show ((affine u).1 : ℚ) = (affine v).1 by rw [scale, scale, hl, hc])
  exact affine_injective (Prod.ext hs (by omega))

private theorem value_mem (w : List Bool) {n x : ℕ} (hx : x ∈ row n) :
    value w x ∈ row (n + w.length) := by
  induction w generalizing n x with
  | nil => simpa [value, affine] using hx
  | cons c w ih =>
    let f : ℕ → ℕ := fun j => (if c then 3 else 2) * j + 1
    have hf : f x ∈ row (n + 1) := by
      cases c <;> simp [f, row, hx]
    have eq : value (c :: w) x = value w (f x) := by
      simp only [value, affine, f]
      ring
    rw [eq, List.length_cons, show n + (w.length + 1) = n + 1 + w.length by omega]
    exact ih hf

private theorem lower (n : ℕ) : 2 ^ n ≤ (row n).card := by
  classical
  let f : (Fin n → Bool) → ℕ := fun w => value (List.ofFn w) 1
  have h : (Finset.univ : Finset (Fin n → Bool)).card ≤ (row n).card := by
    apply Finset.card_le_card_of_injOn f
    · intro w hw
      simpa [f] using value_mem (List.ofFn w) (show 1 ∈ row 0 by simp [row])
    · intro u hu v hv huv
      exact List.ofFn_injective (value_injective (by simp) huv)
  simpa using h

private theorem row_mono (n : ℕ) : row n ⊆ row (n + 1) := by
  intro x hx
  simp [row, hx]

private theorem row_subset (n : ℕ) :
    row (n + 1) ⊆ insert 1 (((row n).image (fun x => 2 * x + 1)) ∪
      ((row n).image (fun x => 3 * x + 1))) := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    intro x hx
    change x ∈ (row (n + 1)).image (fun x => x) ∪
      (row (n + 1)).image (fun x => 2 * x + 1) ∪
      (row (n + 1)).image (fun x => 3 * x + 1) at hx
    simp only [Finset.image_id', Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · have hh := ih hx
      simp only [Finset.mem_insert, Finset.mem_union] at hh ⊢
      rcases hh with hh | hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl (Finset.image_mono _ (row_mono n) hh))
      · exact Or.inr (Or.inr (Finset.image_mono _ (row_mono n) hh))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)

private theorem upper (n : ℕ) : (row (n + 1)).card ≤ 2 * (row n).card + 1 := by
  calc
    _ ≤ (insert 1 (((row n).image (fun x => 2 * x + 1)) ∪
      ((row n).image (fun x => 3 * x + 1)))).card := Finset.card_le_card (row_subset n)
    _ ≤ _ := by
      have h := Finset.card_insert_le 1 (((row n).image (fun x => 2 * x + 1)) ∪
        ((row n).image (fun x => 3 * x + 1)))
      have h' := Finset.card_union_le ((row n).image (fun x => 2 * x + 1))
        ((row n).image (fun x => 3 * x + 1))
      have hx := Finset.card_image_le (s := row n) (f := fun x => 2 * x + 1)
      have hy := Finset.card_image_le (s := row n) (f := fun x => 3 * x + 1)
      omega

private theorem result :
    ∃ k : ℝ, 0 < k ∧ Tendsto (fun n : ℕ => (a n : ℝ) / (k * (2 : ℝ) ^ n))
      atTop (𝓝 1) := by
  let u (n : ℕ) : ℝ := ((a n : ℝ) + 1) / 2 ^ n
  have hu : Antitone u := by
    apply antitone_nat_of_succ_le
    intro n
    have h : (a (n + 1) : ℝ) ≤ 2 * (a n : ℝ) + 1 := by
      exact_mod_cast upper (n + 1)
    change ((a (n + 1) : ℝ) + 1) / 2 ^ (n + 1) ≤ ((a n : ℝ) + 1) / 2 ^ n
    rw [pow_succ]
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith only [mul_le_mul_of_nonneg_right h hp.le]
  have hl (n : ℕ) : 1 ≤ u n := by
    have h : (2 : ℝ) ^ (n + 1) ≤ (a n : ℝ) := by exact_mod_cast lower (n + 1)
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    rw [pow_succ] at h
    exact (le_div_iff₀ hp).2 (by linarith)
  have hb : BddBelow (Set.range u) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hl n⟩
  let k : ℝ := ⨅ n, u n
  have hk : 1 ≤ k := le_ciInf hl
  have ht : Tendsto u atTop (𝓝 k) := tendsto_atTop_ciInf hu hb
  have hz : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hs : Tendsto (fun n : ℕ => (a n : ℝ) / 2 ^ n) atTop (𝓝 k) := by
    convert ht.sub hz using 1
    · funext n
      simp only [u, one_div, inv_pow]
      ring
    · rw [sub_zero]
  refine ⟨k, by linarith, ?_⟩
  have hk0 : k ≠ 0 := by linarith
  convert hs.div_const k using 1
  · funext n
    rw [div_div, mul_comm]
  · rw [div_self hk0]

end OMA.P_oeis_a350606

theorem OMA.solution : type_of% @OMA.S_oeis_a350606.main := by
  exact OMA.P_oeis_a350606.result
