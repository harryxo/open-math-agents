import OMAStatements.S_oeis_a357574
import Mathlib

namespace OMA.P_oeis_a357574

open Finset OMA.S_oeis_a357574
open scoped BigOperators
open Classical

-- The halved sum has exponent j. Its contribution at length 2*m+d is centered
-- at 2^(j-1) in the t coordinate. The exponent zero has a separate endpoint term.
private def center : ℕ → ℤ
  | 0 => 0
  | j + 1 => 2 ^ j

private def start (m : ℕ) (t : ℤ) : ℤ := 2 * t - 2 * (m : ℤ) + 1

private noncomputable def pairs (s : ℤ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range n)).filter fun p =>
    p.1 < p.2 ∧ ∃ j : ℕ, (s + 2 * p.1) + (s + 2 * p.2) = 2 ^ j

private def halfSum (s : ℤ) (p : ℕ × ℕ) : ℤ := s + p.1 + p.2

private theorem mem_pairs (s : ℤ) (n : ℕ) (p : ℕ × ℕ) :
    p ∈ pairs s n ↔ p.1 < n ∧ p.2 < n ∧ p.1 < p.2 ∧
      ∃ j : ℕ, halfSum s p = 2 ^ j := by
  simp only [pairs, mem_filter, mem_product, mem_range, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨j, hj⟩
    cases j with
    | zero => simp only [pow_zero] at hj; omega
    | succ j =>
      rw [pow_succ] at hj
      exact ⟨j, by unfold halfSum; omega⟩
  · rintro ⟨j, hj⟩
    refine ⟨j + 1, ?_⟩
    rw [pow_succ]
    unfold halfSum at hj
    omega

private noncomputable def exponent (s : ℤ) (p : ℕ × ℕ) : ℕ :=
  if h : ∃ j : ℕ, halfSum s p = 2 ^ j then h.choose else 0

private theorem exponent_eq {s : ℤ} {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ pairs s n) (j : ℕ) :
    exponent s p = j ↔ halfSum s p = 2 ^ j := by
  have h := ((mem_pairs s n p).mp hp).2.2.2
  rw [exponent, dif_pos h]
  constructor
  · intro he
    simpa [he] using h.choose_spec
  · intro he
    exact (pow_right_strictMono₀ (by decide : (1 : ℤ) < 2)).injective (h.choose_spec.symm.trans he)

/-- The number of pairs with a fixed power as their sum. -/
private def fiber (m d : ℕ) (t : ℤ) (j : ℕ) : ℕ :=
  (min ((m : ℤ) + center j - t)
    ((m : ℤ) + t - center j + d - if j = 0 then 1 else 0)).toNat

private theorem card_fiber (m d : ℕ) (t : ℤ) (j : ℕ) :
    ((pairs (start m t) (2*m+d)).filter (fun p => exponent (start m t) p = j)).card =
      fiber m d t j := by
  let T : ℤ := 2 ^ j - start m t
  let lo : ℤ := max 0 (T + 1 - (2 * (m : ℤ) + d))
  let hi : ℤ := (T - 1) / 2
  have hmem (p : ℕ × ℕ) :
      p ∈ (pairs (start m t) (2*m+d)).filter (fun p => exponent (start m t) p = j) ↔
        p.1 < 2*m+d ∧ p.2 < 2*m+d ∧ p.1 < p.2 ∧ (p.1 : ℤ) + p.2 = T := by
    rw [mem_filter]
    constructor
    · rintro ⟨hp, he⟩
      have hsum := (exponent_eq hp j).mp he
      have hh := (mem_pairs _ _ _).mp hp
      unfold halfSum at hsum
      exact ⟨hh.1, hh.2.1, hh.2.2.1, by dsimp [T]; omega⟩
    · rintro ⟨h1, h2, hlt, hsum⟩
      have he : halfSum (start m t) p = 2 ^ j := by unfold halfSum; dsimp [T] at hsum; omega
      have hp := (mem_pairs _ _ p).mpr ⟨h1, h2, hlt, j, he⟩
      exact ⟨hp, (exponent_eq hp j).mpr he⟩
  have hcard :
      ((pairs (start m t) (2*m+d)).filter (fun p => exponent (start m t) p = j)).card =
        (Icc lo hi).card := by
    apply card_bij' (fun p _ => (p.1 : ℤ)) (fun i _ => (i.toNat, (T-i).toNat))
    · intro p hp
      obtain ⟨hp1, hp2, hlt, hsum⟩ := (hmem p).mp hp
      simp only [mem_Icc, lo, hi, max_le_iff]
      omega
    · intro i hi'
      simp only [mem_Icc, lo, hi, max_le_iff] at hi'
      rw [hmem]
      omega
    · intro p hp
      have hs := ((hmem p).mp hp).2.2.2
      apply Prod.ext
      · simp
      · simp only
        omega
    · intro i hi'
      simp only [mem_Icc, lo, max_le_iff] at hi'
      omega
  rw [hcard, Int.card_Icc]
  have heq : hi + 1 - lo =
      min ((m : ℤ) + center j - t)
        ((m : ℤ) + t - center j + d - if j = 0 then 1 else 0) := by
    dsimp [hi, lo, T, start]
    cases j with
    | zero =>
      simp only [pow_zero, center, eq_self, if_true]
      omega
    | succ j =>
      simp only [pow_succ, center, Nat.succ_ne_zero, if_false, sub_zero]
      omega
  rw [heq, fiber]

private theorem sum_fibers_le (m d : ℕ) (t : ℤ) (E : Finset ℕ) :
    ∑ j ∈ E, fiber m d t j ≤ pairCount (start m t) (2*m+d) := by
  simp_rw [← card_fiber, Finset.sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

private theorem exists_fibers (m d : ℕ) (t : ℤ) :
    ∃ E : Finset ℕ, (∀ j ∈ E, 0 < fiber m d t j) ∧
      pairCount (start m t) (2*m+d) = ∑ j ∈ E, fiber m d t j := by
  let S := pairs (start m t) (2*m+d)
  let f := exponent (start m t)
  refine ⟨S.image f, ?_, ?_⟩
  · intro j hj
    obtain ⟨p, hp, h⟩ := mem_image.mp hj
    rw [← card_fiber]
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, h⟩⟩
  · exact (card_eq_sum_card_image (f := f) (s := S)).trans
      (sum_congr rfl (fun j _ => card_fiber m d t j))


private theorem center_gap_pos (j : ℕ) : 1 ≤ center (j+1) - center j := by
  cases j with
  | zero => norm_num [center]
  | succ j =>
    simp only [center, pow_succ]
    have h : 0 < (2 : ℤ) ^ j := by positivity
    omega

private theorem center_strict : StrictMono center :=
  strictMono_nat_of_lt_succ fun j => by have := center_gap_pos j; omega

private theorem center_gap_mono : Monotone (fun j => center (j+1) - center j) := by
  apply monotone_nat_of_le_succ
  intro j
  cases j with
  | zero => norm_num [center]
  | succ j =>
    simp only [center, pow_succ]
    have h : 0 < (2 : ℤ) ^ j := by positivity
    omega

private theorem gaps_le (a b l : ℕ) (hab : a ≤ b) :
    center (a+l) - center a ≤ center (b+l) - center b := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := center_gap_mono (show a+l ≤ b+l by omega)
    simp only [Nat.add_succ, Nat.add_zero] at *
    omega

private def centerSum (r : ℕ) : ℤ := ∑ i ∈ range r, center i

-- The score bounds a count supported on r powers. The two halves of the
-- r smallest centers are paired in order, leaving the median unpaired for odd r.
private def score (m d r : ℕ) : ℤ :=
  (r : ℤ) * m + centerSum (r/2) + centerSum ((r+1)/2) - centerSum r + (r/2 : ℕ) * (d : ℤ)

private theorem split_sum (f : ℕ → ℤ) (r : ℕ) :
    ∑ i ∈ range r, f i =
      (∑ i ∈ range (r/2), (f i + f ((r+1)/2+i))) +
        ∑ i ∈ range ((r+1)/2-r/2), f (r/2+i) := by
  let l := r/2
  let u := (r+1)/2
  change (∑ i ∈ range r, f i) = (∑ i ∈ range l, (f i + f (u+i))) +
    ∑ i ∈ range (u-l), f (l+i)
  have hr : r = u+l := by dsimp [u, l]; omega
  have hu : u = l+(u-l) := by dsimp [u, l]; omega
  calc
    ∑ i ∈ range r, f i =
        (∑ i ∈ range u, f i) + ∑ i ∈ range l, f (u+i) := by
          rw [← sum_range_add f u l, ← hr]
    _ = ((∑ i ∈ range l, f i) + ∑ i ∈ range (u-l), f (l+i)) +
        ∑ i ∈ range l, f (u+i) := by rw [← sum_range_add f l (u-l), ← hu]
    _ = _ := by rw [sum_add_distrib]; ac_rfl

private theorem score_split (m d r : ℕ) :
    score m d r =
      (∑ i ∈ range (r/2), (2*(m : ℤ) + center i - center ((r+1)/2+i) + d)) +
        (((r+1)/2-r/2 : ℕ) : ℤ) * m := by
  let l := r/2
  let u := (r+1)/2
  have hr : r = u+l := by dsimp [u, l]; omega
  have hu : u = l+(u-l) := by dsimp [u, l]; omega
  unfold score
  change (r : ℤ) * m + centerSum l + centerSum u - centerSum r + (l : ℤ) * d =
    (∑ i ∈ range l, (2*(m : ℤ) + center i - center (u+i) + d)) + ((u-l : ℕ) : ℤ) * m
  have hp : centerSum r = centerSum u + ∑ i ∈ range l, center (u+i) := by
    unfold centerSum
    rw [← sum_range_add center u l, ← hr]
  rw [hp]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  change _ = (l : ℤ) * (2 * m) + centerSum l - (∑ i ∈ range l, center (u+i)) +
    (l : ℤ) * d + ((u-l : ℕ) : ℤ) * m
  have hlu : l ≤ u := by omega
  have hr' : (r : ℤ) = (u : ℤ) + (l : ℤ) := by exact_mod_cast hr
  rw [hr', Nat.cast_sub hlu]
  ring

private theorem fiber_bounds {m d j : ℕ} {t : ℤ} (hd : d ≤ 1)
    (h : 0 < fiber m d t j) :
    ((fiber m d t j : ℕ) : ℤ) ≤ (m : ℤ) + center j - t ∧
      ((fiber m d t j : ℕ) : ℤ) ≤ (m : ℤ) + t - center j + d ∧
      ((fiber m d t j : ℕ) : ℤ) ≤ (m : ℤ) := by
  unfold fiber at *
  have he : (0 : ℤ) ≤ (if j = 0 then 1 else 0) := by split <;> omega
  rcases min_cases ((m : ℤ)+center j-t)
      ((m : ℤ)+t-center j+d-(if j=0 then 1 else 0)) with ⟨hmin, hle⟩ | ⟨hmin, hle⟩
  · rw [hmin] at *
    omega
  · rw [hmin] at *
    omega

private noncomputable def ranked (E : Finset ℕ) (i : ℕ) : ℕ :=
  if hi : i < E.card then E.orderEmbOfFin rfl ⟨i, hi⟩ else 0

private theorem ranked_mem {E : Finset ℕ} {i : ℕ} (hi : i < E.card) : ranked E i ∈ E := by
  rw [ranked, dif_pos hi]
  exact orderEmbOfFin_mem E rfl _

private theorem ranked_strict {E : Finset ℕ} {i j : ℕ} (hij : i < j) (hj : j < E.card) :
    ranked E i < ranked E j := by
  rw [ranked, dif_pos (hij.trans hj), ranked, dif_pos hj]
  exact (E.orderEmbOfFin rfl).strictMono (show (⟨i, hij.trans hj⟩ : Fin E.card) < ⟨j, hj⟩ from hij)

private theorem ranked_add_le (E : Finset ℕ) (a l : ℕ) (h : a+l < E.card) :
    ranked E a + l ≤ ranked E (a+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hlt := ranked_strict (E := E) (i := a+l) (j := a+(l+1)) (by omega) h
    have hle := ih (by omega)
    omega

private theorem sum_ranked (E : Finset ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ E, f j = ∑ i ∈ range E.card, f (ranked E i) := by
  have he : ∀ i : Fin E.card, ranked E i = E.orderEmbOfFin rfl i := by
    intro i
    simp only [ranked, dif_pos i.isLt]
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [he]
  let e := (E.orderEmbOfFin rfl).toEmbedding
  calc
    ∑ j ∈ E, f j = ∑ j ∈ (univ : Finset (Fin E.card)).map e, f j := by
      rw [map_orderEmbOfFin_univ]
    _ = _ := sum_map _ _ _

private theorem fiber_sum_score (m d : ℕ) (hd : d ≤ 1) (t : ℤ) (E : Finset ℕ)
    (hpos : ∀ j ∈ E, 0 < fiber m d t j) :
    (∑ j ∈ E, (fiber m d t j : ℤ)) ≤ score m d E.card := by
  let r := E.card
  let l := r/2
  let u := (r+1)/2
  have hr : r = u+l := by dsimp [u, l]; omega
  have hlu : l ≤ u := by dsimp [u, l]; omega
  rw [sum_ranked, split_sum, score_split]
  change (∑ i ∈ range l, ((fiber m d t (ranked E i) : ℤ) + fiber m d t (ranked E (u+i)))) +
    (∑ i ∈ range (u-l), (fiber m d t (ranked E (l+i)) : ℤ)) ≤
      (∑ i ∈ range l, (2*(m : ℤ) + center i - center (u+i) + d)) + ((u-l : ℕ) : ℤ) * m
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    have hi' : i < l := mem_range.mp hi
    have h1 : i < E.card := by change i < r; omega
    have h2 : u+i < E.card := by change u+i < r; omega
    have hb := ranked_add_le E i u (by simpa [Nat.add_comm] using h2)
    have ha := ranked_add_le E 0 i (by simpa using h1)
    have hle : i ≤ ranked E i := by simpa using (le_trans (Nat.le_add_left i (ranked E 0)) ha)
    have hgap := gaps_le i (ranked E i) u hle
    have hp := center_strict.monotone (show ranked E i+u ≤ ranked E (u+i) by
      simpa [Nat.add_comm] using hb)
    have hl := fiber_bounds hd (hpos _ (ranked_mem h1))
    have hh := fiber_bounds hd (hpos _ (ranked_mem h2))
    rw [Nat.add_comm i u] at hgap
    omega
  · have he : (∑ _ ∈ range (u-l), (m : ℤ)) = ((u-l : ℕ) : ℤ) * m := by
      simp
    rw [← he]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hj : l+i < E.card := by change l+i < r; omega
    exact (fiber_bounds hd (hpos _ (ranked_mem hj))).2.2


private theorem left_le_fiber (m d j : ℕ) (t : ℤ) (ht : center j ≤ t)
    (h0 : 1 ≤ 2*t+(d : ℤ)) :
    (m : ℤ) + center j - t ≤ (fiber m d t j : ℤ) := by
  unfold fiber
  have hm : (m : ℤ)+center j-t ≤ (m : ℤ)+t-center j+d-(if j=0 then 1 else 0) := by
    split
    · rename_i hj
      subst j
      simp only [center] at *
      omega
    · omega
  rw [min_eq_left hm]
  omega

private theorem right_le_fiber (m d j : ℕ) (t : ℤ) (hj : 0 < j)
    (ht : t+(d : ℤ) ≤ center j) :
    (m : ℤ) + t - center j + d ≤ (fiber m d t j : ℤ) := by
  unfold fiber
  rw [if_neg (by omega : j ≠ 0), sub_zero, min_eq_right (by omega)]
  omega

-- At a median the two affine bounds agree with the selected sides of the
-- pair-count formula. Including any further powers can only increase the count.
private theorem score_le_count (m d r : ℕ) (hd : d ≤ 1) (hr₀ : 2 ≤ r) :
    ∃ t : ℤ, score m d r ≤ (pairCount (start m t) (2*m+d) : ℤ) := by
  let l := r/2
  let u := (r+1)/2
  let t : ℤ := center l - if r % 2 = 0 then (d : ℤ) else 0
  have hl : 1 ≤ l := by dsimp [l]; omega
  have hu : l ≤ u := by dsimp [l, u]; omega
  have hcl : 1 ≤ center l := by
    have h := center_strict (show 0 < l by omega)
    change (0 : ℤ) < center l at h
    omega
  have ht₀ : 1 ≤ 2*t+(d : ℤ) := by
    dsimp [t]
    split <;> omega
  have hcount : (∑ j ∈ range r, (fiber m d t j : ℤ)) ≤
      (pairCount (start m t) (2*m+d) : ℤ) := by
    exact_mod_cast sum_fibers_le m d t (range r)
  refine ⟨t, le_trans ?_ hcount⟩
  rw [split_sum (fun i => (fiber m d t i : ℤ)) r, score_split]
  change (∑ i ∈ range l, (2*(m : ℤ) + center i - center (u+i) + d)) +
      ((u-l : ℕ) : ℤ) * m ≤
    (∑ i ∈ range l, ((fiber m d t i : ℤ) + fiber m d t (u+i))) +
      ∑ i ∈ range (u-l), (fiber m d t (l+i) : ℤ)
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hc := center_strict hi'
    have hleft : center i ≤ t := by
      dsimp [t]
      split <;> omega
    have hright : t + (d : ℤ) ≤ center (u+i) := by
      dsimp [t]
      split
      · exact (sub_add_cancel (center l) (d : ℤ)).le.trans (center_strict.monotone (by omega))
      · rename_i hodd
        have hlt : l < u+i := by dsimp [u, l] at *; omega
        have hh := center_strict hlt
        omega
    have h1 := left_le_fiber m d i t hleft ht₀
    have h2 := right_le_fiber m d (u+i) t (by omega) hright
    omega
  · have he : ((u-l : ℕ) : ℤ) * m = ∑ _ ∈ range (u-l), (m : ℤ) := by simp
    rw [he]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hodd : r % 2 ≠ 0 := by dsimp [u, l] at hi'; omega
    have hi₀ : i = 0 := by dsimp [u, l] at hi'; omega
    have ht : t = center l := by simp [t, hodd]
    simpa [hi₀, ht] using (left_le_fiber m d l t ht.ge ht₀)

private theorem count_le_max (m d R : ℕ) (hd : d ≤ 1)
    (hmax : ∀ r : ℕ, score m d r ≤ score m d R)
    (s : ℤ) (hs : Odd s) :
    (pairCount s (2*m+d) : ℤ) ≤ score m d R := by
  obtain ⟨v, hv⟩ := hs
  let t : ℤ := v + (m : ℤ)
  have hst : s = start m t := by dsimp [start, t]; omega
  rw [hst]
  obtain ⟨E, hpos, hE⟩ := exists_fibers m d t
  rw [hE, Nat.cast_sum]
  exact (fiber_sum_score m d hd t E hpos).trans (hmax E.card)

private theorem a_eq_score (m d R : ℕ) (hd : d ≤ 1) (hR : 2 ≤ R)
    (hmax : ∀ r : ℕ, score m d r ≤ score m d R) :
    (a (2*m+d) : ℤ) = score m d R := by
  have hnonneg : 0 ≤ score m d R := by
    have h := hmax 0
    simpa [score, centerSum] using h
  have hbound : ∀ s : ℤ, Odd s → pairCount s (2*m+d) ≤ (score m d R).toNat := by
    intro s hs
    have h := count_le_max m d R hd hmax s hs
    omega
  obtain ⟨t, ht⟩ := score_le_count m d R hd hR
  have hodd : Odd (start m t) := ⟨t - (m : ℤ), by unfold start; ring⟩
  have hmem : pairCount (start m t) (2*m+d) ∈
      {c | ∃ s : ℤ, Odd s ∧ pairCount s (2*m+d) = c} := ⟨start m t, hodd, rfl⟩
  unfold a
  have hup : sSup {c | ∃ s : ℤ, Odd s ∧ pairCount s (2*m+d) = c} ≤ (score m d R).toNat :=
    csSup_le ⟨_, hmem⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hbound s hs)
  have hlo : pairCount (start m t) (2*m+d) ≤
      sSup {c | ∃ s : ℤ, Odd s ∧ pairCount s (2*m+d) = c} :=
    le_csSup ⟨_, by rintro _ ⟨s, hs, rfl⟩; exact hbound s hs⟩ hmem
  omega


private def incrementCost (d r : ℕ) : ℤ :=
  center r - center (r/2) - ((r%2 : ℕ) : ℤ) * d

private theorem centerSum_succ (r : ℕ) : centerSum (r+1) = centerSum r + center r :=
  sum_range_succ center r

private theorem score_succ (m d r : ℕ) :
    score m d (r+1) = score m d r + (m : ℤ) - incrementCost d r := by
  have hdiv : (r+1+1)/2 = r/2+1 := by omega
  have hcast : (((r+1)/2 : ℕ) : ℤ) = ((r/2 : ℕ) : ℤ) + ((r%2 : ℕ) : ℤ) := by omega
  unfold score incrementCost
  rw [hdiv, centerSum_succ (r/2), centerSum_succ r, hcast]
  push_cast
  ring

private theorem cost_mono (d : ℕ) (hd : d ≤ 1) : Monotone (incrementCost d) := by
  apply monotone_nat_of_le_succ
  intro r
  by_cases h : r%2 = 0
  · have hdiv : (r+1)/2 = r/2 := by omega
    have hmod : (r+1)%2 = 1 := by omega
    simp only [incrementCost, hdiv, hmod, h, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul]
    have := center_gap_pos r
    omega
  · have hdiv : (r+1)/2 = r/2+1 := by omega
    have hmod : (r+1)%2 = 0 := by omega
    have hmod' : r%2 = 1 := by omega
    simp only [incrementCost, hdiv, hmod, hmod', Nat.cast_one, Nat.cast_zero, one_mul, zero_mul]
    have hgap := center_gap_mono (show r/2 ≤ r by omega)
    change center (r/2+1) - center (r/2) ≤ center (r+1) - center r at hgap
    omega

private theorem score_max (m d R : ℕ) (hd : d ≤ 1)
    (hlo : incrementCost d (R-1) ≤ (m : ℤ)) (hhi : (m : ℤ) ≤ incrementCost d R) :
    ∀ r : ℕ, score m d r ≤ score m d R := by
  have hmono := cost_mono d hd
  have hg : Monotone fun r => score m d (min r R) := by
    apply monotone_nat_of_le_succ
    intro r
    by_cases h : r < R
    · simp only [min_eq_left h.le, min_eq_left (show r+1 ≤ R by omega)]
      have hb := hmono (show r ≤ R-1 by omega)
      rw [score_succ]
      omega
    · simp only [min_eq_right (show R ≤ r by omega), min_eq_right (show R ≤ r+1 by omega), le_refl]
  have hs : AntitoneOn (score m d) (Set.Ici R) := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro r hr
    have hb := hmono hr
    rw [score_succ]
    omega
  intro r
  by_cases h : r ≤ R
  · simpa [min_eq_left h] using hg h
  · exact hs (by simp) (show R ≤ r by omega) (by omega)

private theorem twice_center (j : ℕ) (hj : j > 0) : 2 * center j = 2 ^ j := by
  cases j with
  | zero => omega
  | succ j => simp [center, pow_succ, mul_comm]

private theorem threshold (k : ℕ) (hk : 0 < k) :
    (A129868 k : ℤ) = 2 * (center (2*k+1) - center k) - 1 := by
  have hp : (2 : ℕ)^k < 2^(2*k+1) :=
    pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) (by omega)
  unfold A129868
  rw [Nat.cast_sub (by omega), Nat.cast_sub hp.le]
  push_cast
  rw [mul_sub, twice_center _ (by omega), twice_center k hk]

private theorem cost_odd (d k : ℕ) :
    incrementCost d (2*k+1) = center (2*k+1) - center k - (d : ℤ) := by
  unfold incrementCost
  rw [show (2*k+1)/2 = k by omega, show (2*k+1)%2 = 1 by omega]
  simp

private theorem cost_even (d k : ℕ) : incrementCost d (2*k) = incrementCost 0 (2*k) := by
  unfold incrementCost
  simp [show (2*k)%2 = 0 by omega]

theorem even_step (n k : ℕ) (hn : 1 ≤ n) (hEven : Even n) (hk : 1 ≤ k)
    (hl : A129868 (k-1) < n) (hh : n < A129868 k) : a (n+1) - a n = k := by
  obtain ⟨m, hm⟩ := hEven
  have hn' : n = 2*m := by omega
  have hm₁ : 1 ≤ m := by omega
  have hlo (d : ℕ) : incrementCost d (2*k-1) ≤ (m : ℤ) := by
    by_cases h : k = 1
    · subst k
      norm_num [incrementCost, center]
      omega
    · have hb := threshold (k-1) (by omega)
      have hh' : (A129868 (k-1) : ℤ) < 2 * (m : ℤ) := by exact_mod_cast (hn' ▸ hl)
      rw [show 2*k-1 = 2*(k-1)+1 by omega, cost_odd]
      omega
  have hhi (d : ℕ) (hd : d ≤ 1) : (m : ℤ) ≤ incrementCost d (2*k+1) := by
    have hb := threshold k hk
    have hh' : 2*(m : ℤ) < (A129868 k : ℤ) := by exact_mod_cast (hn' ▸ hh)
    rw [cost_odd]
    omega
  -- Both parities have the same maximizing number of powers in this range.
  let R := if (m : ℤ) ≤ incrementCost 0 (2*k) then 2*k else 2*k+1
  have hR : 2 ≤ R := by dsimp [R]; split <;> omega
  have hhalf : R/2 = k := by dsimp [R]; split <;> omega
  have hmax (d : ℕ) (hd : d ≤ 1) : ∀ r : ℕ, score m d r ≤ score m d R := by
    apply score_max m d R hd
    · dsimp [R]
      split
      · exact hlo d
      · rename_i h
        rw [show 2*k+1-1 = 2*k by omega, cost_even]
        omega
    · dsimp [R]
      split
      · rename_i h
        simpa only [cost_even d k] using h
      · exact hhi d hd
  have h0 := a_eq_score m 0 R (by omega) hR (hmax 0 (by omega))
  have h1 := a_eq_score m 1 R (by omega) hR (hmax 1 (by omega))
  rw [Nat.add_zero] at h0
  have hdiff : score m 1 R = score m 0 R + (k : ℤ) := by
    simp [score, hhalf]
  rw [hn']
  omega

end OMA.P_oeis_a357574

theorem OMA.solution : type_of% @OMA.S_oeis_a357574.main := by
  exact OMA.P_oeis_a357574.even_step
