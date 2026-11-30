import OMAStatements.S_mo_280322
import Mathlib

namespace OMA.P_mo_280322

open OMA.S_mo_280322

private def contraction (n : ℤ) : ℚ :=
  1 - 1 / (n : ℚ) ^ 2

private def factor (n : ℤ) : List Bool → ℚ
  | [] => 1
  | add :: tail =>
    let next := n + stepSize add
    contraction next * factor next tail

private def moment (n c : ℤ) (center coeff : ℚ) : ℚ :=
  let p := fraction n c
  (p - center) ^ 2 + p * (1 - p) * (1 - coeff)

private theorem shorter_after_step (n : ℤ) (add : Bool) (tail : List Bool)
    (h : ((add :: tail).length : ℤ) < n) :
    (tail.length : ℤ) < n + stepSize add := by
  cases add <;> simp [stepSize] at h ⊢ <;> omega

-- The conditional mean is unchanged, and the conditional mean of p * (1 - p)
-- is multiplied by the contraction at the next total.
private theorem moment_step (n c : ℤ) (center coeff : ℚ) (add : Bool)
    (hn : n ≠ 0) (hnext : n + stepSize add ≠ 0) :
    fraction n c * moment (n + stepSize add) (c + stepSize add) center coeff +
      (1 - fraction n c) * moment (n + stepSize add) c center coeff =
    moment n c center (contraction (n + stepSize add) * coeff) := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hnextq : ((n + stepSize add : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hnext
  cases add <;> simp [stepSize, moment, fraction, contraction] at hnextq ⊢ <;>
    push_cast at hnextq ⊢ <;> field_simp [hnq, hnextq] <;> ring

private theorem average_eq_moment (n c : ℤ) (center : ℚ) (schedule : List Bool)
    (hn : (schedule.length : ℤ) < n) :
    average (fun r => (r - center) ^ 2) n c schedule =
      moment n c center (factor n schedule) := by
  induction schedule generalizing n c with
  | nil => simp [average, moment, factor]
  | cons add tail ih =>
      have hnext := shorter_after_step n add tail hn
      simp only [average, factor, ih _ (c + stepSize add) hnext, ih _ c hnext]
      exact moment_step n c center _ add (by omega) (by omega)

private theorem contraction_nonneg {n : ℤ} (hn : 0 < n) : 0 ≤ contraction n := by
  have hnq : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  unfold contraction
  apply sub_nonneg.mpr
  have hpow : (1 : ℚ) ≤ (n : ℚ) ^ 2 := by
    simpa using (pow_le_pow_left₀ (show (0 : ℚ) ≤ 1 by norm_num) hnq 2)
  simpa using (one_div_le_one_div_of_le (show (0 : ℚ) < 1 by norm_num) hpow)

private theorem contraction_le {a b : ℤ} (ha : 0 < a) (hab : a ≤ b) :
    contraction a ≤ contraction b := by
  have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  exact sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ haq.le habq 2)) 1

private theorem factor_nonneg (n : ℤ) (schedule : List Bool)
    (hn : (schedule.length : ℤ) < n) : 0 ≤ factor n schedule := by
  induction schedule generalizing n with
  | nil => simp [factor]
  | cons add tail ih =>
      have hnext := shorter_after_step n add tail hn
      simp only [factor]
      exact mul_nonneg (contraction_nonneg (by omega)) (ih _ hnext)

private def postTotal (n : ℤ) (initialSegment : List Bool) : ℤ :=
  n + (initialSegment.length : ℤ) - 2 * (initialSegment.count false : ℤ)

private theorem postTotal_nil (n : ℤ) : postTotal n [] = n := by
  simp [postTotal]

private theorem postTotal_cons (n : ℤ) (add : Bool) (tail : List Bool) :
    postTotal n (add :: tail) = postTotal (n + stepSize add) tail := by
  cases add <;> simp [postTotal, stepSize, List.count_cons] <;> omega

-- Comparing the deterministic totals at every draw compares the products
-- of the conditional contraction factors.
private theorem factor_le {n₁ n₂ : ℤ} {left right : List Bool}
    (hl : (left.length : ℤ) < n₁) (hr : (right.length : ℤ) < n₂)
    (lengths : left.length = right.length)
    (prefixes : ∀ k ≤ left.length, postTotal n₁ (left.take k) ≤ postTotal n₂ (right.take k)) :
    factor n₁ left ≤ factor n₂ right := by
  induction left generalizing n₁ n₂ right with
  | nil => cases right <;> simp_all [factor]
  | cons a left ih =>
      cases right with
      | nil => simp at lengths
      | cons b right =>
          have hleft := shorter_after_step n₁ a left hl
          have hright := shorter_after_step n₂ b right hr
          have hfirst : n₁ + stepSize a ≤ n₂ + stepSize b := by
            simpa [List.take_succ_cons, postTotal_cons, postTotal_nil] using
              prefixes 1 (by simp)
          simp only [factor]
          refine mul_le_mul (contraction_le (by omega) hfirst) ?_
            (factor_nonneg _ _ hleft) (contraction_nonneg (by omega))
          refine ih hleft hright (by simpa using lengths) ?_
          intro k hk
          simpa only [List.take_succ_cons, postTotal_cons] using
            prefixes (k + 1) (by simpa using hk)

private theorem length_removalsFirst (schedule : List Bool) :
    (removalsFirst schedule).length = schedule.length := by
  simpa [removalsFirst] using List.count_false_add_count_true schedule

private theorem prefix_total_min (n : ℤ) (schedule : List Bool) (k : ℕ)
    (hk : k ≤ schedule.length) :
    postTotal n ((removalsFirst schedule).take k) ≤ postTotal n (schedule.take k) := by
  have hcount : ((removalsFirst schedule).take k).count false =
      min k (schedule.count false) := by
    simp [removalsFirst, List.take_append, List.count_replicate]
  have hmax : (schedule.take k).count false ≤ min k (schedule.count false) :=
    le_min (List.count_le_length.trans (List.length_take_le k schedule))
      ((List.take_prefix k schedule).count_le false)
  have hlength : ((removalsFirst schedule).take k).length = k := by
    rw [List.length_take, length_removalsFirst, min_eq_left hk]
  have hlength' : (schedule.take k).length = k := by
    rw [List.length_take, min_eq_left hk]
  unfold postTotal
  rw [hlength, hlength', hcount]
  omega

end OMA.P_mo_280322

open OMA.P_mo_280322 OMA.S_mo_280322 in
theorem OMA.solution : type_of% @OMA.S_mo_280322.main := by
  intro n c schedule hc hs
  dsimp only
  have hn : (schedule.length : ℤ) < (n : ℤ) := by exact_mod_cast hs
  have hn' : ((removalsFirst schedule).length : ℤ) < (n : ℤ) := by
    rwa [length_removalsFirst]
  have hfactor : factor n (removalsFirst schedule) ≤ factor n schedule := by
    refine factor_le hn' hn (length_removalsFirst schedule) ?_
    intro k hk
    apply prefix_total_min
    rwa [length_removalsFirst] at hk
  have hp : 0 ≤ fraction (n : ℤ) (c : ℤ) := by unfold fraction; positivity
  have hp' : fraction (n : ℤ) (c : ℤ) ≤ 1 := by
    have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
    unfold fraction
    push_cast
    rw [div_le_iff₀ hnq, one_mul]
    exact_mod_cast hc
  rw [average_eq_moment _ _ _ _ hn, average_eq_moment _ _ _ _ hn']
  unfold moment
  exact add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hfactor 1)
      (mul_nonneg hp (sub_nonneg.mpr hp')))
