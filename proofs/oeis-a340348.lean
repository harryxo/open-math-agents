import OMAStatements.S_oeis_a340348
import Mathlib

namespace OMA.P_oeis_a340348

open OMA.S_oeis_a340348

private def value (l : List ℕ) : ℕ := Nat.ofDigits 10 l.reverse

private theorem value_decimal (n : ℕ) : value (decimal n) = n := by
  simp [value, decimal, Nat.ofDigits_digits]

private theorem value_append (l r : List ℕ) :
    value (l ++ r) = value r + 10 ^ r.length * value l := by
  simp [value, Nat.ofDigits_append]

private theorem decimal_ne_nil {n : ℕ} (hn : 0 < n) : decimal n ≠ [] := by
  intro h
  have hzero := congrArg value h
  rw [value_decimal] at hzero
  change n = 0 at hzero
  omega

private theorem decimal_mem {n z : ℕ} (h : z ∈ decimal n) : z < 10 := by
  exact Nat.digits_lt_base (by decide) (by simpa [decimal] using h)

private theorem decimal_head (n : ℕ) : (decimal n).head? ≠ some 0 := by
  intro h
  have hn : n ≠ 0 := by
    intro hn
    simp [hn, decimal] at h
  have hne := (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hn
  apply Nat.getLast_digit_ne_zero 10 hn
  simpa only [decimal, List.head?_reverse, List.getLast?_eq_some_getLast hne, Option.some.injEq] using h

private def Good (l : List ℕ) : Prop :=
  l ≠ [] ∧ l.head? ≠ some 0 ∧ ∀ z ∈ l, z < 10

private theorem head_append {l r : List ℕ} (h : l ≠ []) :
    (l ++ r).head? = l.head? := by
  cases l <;> simp_all

private theorem good_append {l r : List ℕ} (hl : Good l) (hr : ∀ z ∈ r, z < 10) :
    Good (l ++ r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact hl.1 (List.append_eq_nil_iff.mp h).1
  · simpa only [head_append hl.1] using hl.2.1
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hl.2.2 _ hz
    · exact hr _ hz

private theorem decimal_value {l : List ℕ} (h : Good l) : decimal (value l) = l := by
  have hlast (hn : l.reverse ≠ []) : l.reverse.getLast hn ≠ 0 := by
    intro hz
    apply h.2.1
    rw [← List.getLast?_reverse, List.getLast?_eq_some_getLast hn, hz]
  unfold decimal value
  rw [Nat.digits_ofDigits 10 (by decide) _ (by simpa using h.2.2) hlast, List.reverse_reverse]

private theorem pair_length {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (decimal (x + y)).length ≤ (decimal x).length + (decimal y).length := by
  unfold decimal
  simp only [List.length_reverse]
  apply (Nat.digits_length_le_iff (by decide) _).mpr
  rw [pow_add]
  have hx' := Nat.lt_base_pow_length_digits (b := 10) (m := x) (by decide)
  have hy' := Nat.lt_base_pow_length_digits (b := 10) (m := y) (by decide)
  exact (Nat.add_lt_add hx' hy').trans_le (add_le_mul (by omega) (by omega))

-- The first pair has unmatched digits, and later pairs cannot shorten that suffix.
private theorem first_length {a : ℕ → ℕ} (ha : Valid a) :
    (output a 1).length < (input a 1).length := by
  obtain ⟨r, hr⟩ := ha.2.2 1
  have hrne : r ≠ [] := by
    intro h
    subst r
    simp only [List.append_nil, input, output, List.nil_append, Nat.mul_zero, Nat.zero_add] at hr
    have he := congrArg value hr
    simp only [value_append, value_decimal] at he
    have hpos := ha.1 0
    have hpow := Nat.lt_base_pow_length_digits (b := 10) (m := a 1) (by decide)
    simp only [decimal, List.length_reverse] at he
    have hmul := Nat.mul_lt_mul_of_pos_right (show 1 < 10 ^ (Nat.digits 10 (a 1)).length by
      have := ha.1 1
      omega) hpos
    omega
  rw [← hr, List.length_append]
  exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hrne)

private theorem length_strict {a : ℕ → ℕ} (ha : Valid a) (n : ℕ) :
    (output a (n + 1)).length < (input a (n + 1)).length := by
  induction n with
  | zero => exact first_length ha
  | succ n ih =>
    have h := pair_length (ha.1 (2 * (n + 1))) (ha.1 (2 * (n + 1) + 1))
    simp only [input, output, List.length_append] at *
    omega

private theorem residual {a : ℕ → ℕ} (ha : Valid a) (k : ℕ) (hk : 0 < k) :
    ∃ d, Good d ∧ input a k = output a k ++ d := by
  obtain ⟨d, hd⟩ := ha.2.2 k
  refine ⟨d, ⟨?_, ?_, ?_⟩, hd.symm⟩
  · intro h
    subst d
    have hlen : (output a k).length < (input a k).length := by
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      exact length_strict ha n
    simp [← hd] at hlen
  · obtain ⟨r, hr⟩ := ha.2.2 (k + 1)
    have he : decimal (a (2 * k) + a (2 * k + 1)) ++ r =
        d ++ (decimal (a (2 * k)) ++ decimal (a (2 * k + 1))) := by
      apply List.append_right_injective (output a k)
      simpa only [output, input, ← hd, List.append_assoc] using hr
    have hhead := congrArg List.head? he
    intro hz
    have hdne : d ≠ [] := by
      intro h
      simp [h] at hz
    rw [head_append (decimal_ne_nil (Nat.add_pos_left (ha.1 _) _)), head_append hdne, hz] at hhead
    exact decimal_head _ hhead
  · have hin (n : ℕ) : ∀ z ∈ input a n, z < 10 := by
      induction n with
      | zero => simp [input]
      | succ n ih => simpa only [input, List.mem_append, or_imp, forall_and] using
          (show (∀ z ∈ input a n, z < 10) ∧ (∀ z ∈ decimal (a (2 * n)), z < 10) ∧
              (∀ z ∈ decimal (a (2 * n + 1)), z < 10) from ⟨ih, fun _ => decimal_mem, fun _ => decimal_mem⟩)
    intro z hz
    exact hin k z (by rw [← hd]; exact List.mem_append_right _ hz)

private def copies (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => w ++ copies w n

private theorem copies_end (w : List ℕ) (n : ℕ) :
    copies w n ++ w = w ++ copies w n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp only [copies, List.append_assoc, ih]

private theorem copies_length (w : List ℕ) (n : ℕ) :
    (copies w n).length = n * w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul, Nat.add_comm]

private theorem copies_mem {w : List ℕ} (h : ∀ z ∈ w, z < 10) (n : ℕ) :
    ∀ z ∈ copies w n, z < 10 := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp only [copies, List.mem_append, or_imp]; exact fun z => ⟨h z, ih z⟩

private def padded (d : List ℕ) (m : ℕ) : List ℕ :=
  d ++ List.replicate (decimal m).length 0

private theorem padded_good {d : List ℕ} (hd : Good d) (m : ℕ) : Good (padded d m) :=
  good_append hd (by simp [List.mem_replicate])

-- Repeat the block consisting of the residual digits followed by the new first term.
-- The last block of the second term has zeroes in place of that first term.
private theorem fresh_second {d : List ℕ} (hd : Good d) (m B : ℕ) :
    ∃ x, B < x ∧ d ++ (decimal m ++ decimal x) = decimal (m + x) ++ padded d m := by
  let w := d ++ decimal m
  let r := padded d m
  let t := (decimal B).length
  let p := copies w (t + 1)
  let x := value (p ++ r)
  have hw : Good w := good_append hd (fun _ => decimal_mem)
  have hr : Good r := padded_good hd m
  have hpr : Good (p ++ r) := by
    simpa only [p, copies, List.append_assoc] using
      (good_append hw (fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact copies_mem hw.2.2 t z hz
        · exact hr.2.2 z hz) : Good (w ++ (copies w t ++ r)))
  have hpw : Good (p ++ w) := by
    simpa only [p, copies, List.append_assoc] using
      (good_append hw (fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact copies_mem hw.2.2 t z hz
        · exact hw.2.2 z hz) : Good (w ++ (copies w t ++ w)))
  have hl : r.length = w.length := by simp [r, w, padded]
  have hv : value r + m = value w := by
    have hz : value (List.replicate (decimal m).length 0) = 0 := by
      simp [value]
    simp [r, w, padded, value_append, value_decimal, hz, Nat.add_comm]
  have hdx : decimal x = p ++ r := decimal_value hpr
  have hsum : m + x = value (p ++ w) := by
    dsimp only [x]
    rw [value_append, value_append, hl, ← hv]
    ac_rfl
  have hwlen := List.length_pos_iff.mpr hw.1
  have hlen : t < (decimal x).length := by
    rw [hdx, List.length_append, (show p.length = (t + 1) * w.length by exact copies_length _ _)]
    have := Nat.mul_le_mul_left (t + 1) (show 1 ≤ w.length by omega)
    omega
  refine ⟨x, ?_, ?_⟩
  · by_contra! h
    have h' := Nat.le_length_digits_le 10 x B h
    simp only [t, decimal, List.length_reverse] at hlen
    omega
  · rw [hdx, hsum, decimal_value hpw]
    change d ++ (decimal m ++ (p ++ r)) = (p ++ w) ++ r
    rw [← List.append_assoc d, ← List.append_assoc w, copies_end w (t + 1)]

private structure State where
  pending : List ℕ
  good : Good pending
  bound : ℕ

private noncomputable def advance (s : State) (m : ℕ) : State :=
  ⟨padded s.pending m, padded_good s.good m,
    Classical.choose (fresh_second s.good m (max s.bound m))⟩

private theorem advance_gt (s : State) (m : ℕ) :
    max s.bound m < (advance s m).bound :=
  (Classical.choose_spec (fresh_second s.good m (max s.bound m))).1

private theorem advance_match (s : State) (m : ℕ) :
    s.pending ++ (decimal m ++ decimal (advance s m).bound) =
      decimal (m + (advance s m).bound) ++ (advance s m).pending :=
  (Classical.choose_spec (fresh_second s.good m (max s.bound m))).2

private theorem prefixes_congr {a b : ℕ → ℕ} (n : ℕ) (h : ∀ i < 2 * n, b i = a i) :
    input b n = input a n ∧ output b n = output a n := by
  induction n with
  | zero => simp [input, output]
  | succ n ih =>
    obtain ⟨hi, ho⟩ := ih (fun i hi => h i (by omega))
    simp only [input, output, hi, ho, h (2 * n) (by omega), h (2 * n + 1) (by omega),
      and_self]

private theorem replace_first {a : ℕ → ℕ} (ha : Valid a) {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hfresh : ∀ i < 2 * k, a i ≠ m) :
    ∃ b : ℕ → ℕ, Valid b ∧ (∀ i < 2 * k, b i = a i) ∧ b (2 * k) = m := by
  obtain ⟨d, hd, hinit⟩ := residual ha k hk
  let B := ∑ i ∈ Finset.range (2 * k), a i
  have bounded (i : ℕ) (hi : i < 2 * k) : a i ≤ B :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_range.mpr hi)
  -- After the prescribed term, choose all subsequent terms above the preceding bound.
  let proposal (j : ℕ) (s : State) := if j = 0 then m else s.bound + 1
  let s : ℕ → State := fun j => Nat.rec (⟨d, hd, B⟩ : State)
    (fun j previous => advance previous (proposal j previous)) j
  let p (j : ℕ) := proposal j (s j)
  have next_state (j : ℕ) : s (j + 1) = advance (s j) (p j) := rfl
  have second_gt (j : ℕ) : max (s j).bound (p j) < (s (j + 1)).bound := by
    rw [next_state]
    exact advance_gt _ _
  let tail (i : ℕ) := if i % 2 = 0 then p (i / 2) else (s (i / 2 + 1)).bound
  have tail_even (j : ℕ) : tail (2 * j) = p j := by
    simp only [tail, show 2 * j % 2 = 0 by omega, if_true, show 2 * j / 2 = j by omega]
  have tail_odd (j : ℕ) : tail (2 * j + 1) = (s (j + 1)).bound := by
    simp only [tail, show ¬ (2 * j + 1) % 2 = 0 by omega, if_false,
      show (2 * j + 1) / 2 = j by omega]
  have tail_zero : tail 0 = m := by
    simpa [p, proposal] using tail_even 0
  have tail_mono : StrictMono tail := by
    apply strictMono_nat_of_lt_succ
    intro i
    obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
    · rw [tail_even, tail_odd]
      exact (le_max_right _ _).trans_lt (second_gt j)
    · rw [tail_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, tail_even]
      simp [p, proposal]
  have tail_large (i : ℕ) (hi : 0 < i) : B < tail i := by
    have h1 : B < tail 1 := by
      have h := (le_max_left (s 0).bound (p 0)).trans_lt (second_gt 0)
      rw [show 1 = 2 * 0 + 1 by decide, tail_odd]
      exact h
    exact h1.trans_le (tail_mono.monotone (by omega))
  let b (i : ℕ) := if i < 2 * k then a i else tail (i - 2 * k)
  have agree (i : ℕ) (hi : i < 2 * k) : b i = a i := if_pos hi
  have at_start : b (2 * k) = m := by simp [b, tail_zero]
  have b_even (j : ℕ) : b (2 * (k + j)) = p j := by
    simp only [b, if_neg (by omega : ¬ 2 * (k + j) < 2 * k),
      show 2 * (k + j) - 2 * k = 2 * j by omega, tail_even]
  have b_odd (j : ℕ) : b (2 * (k + j) + 1) = (s (j + 1)).bound := by
    simp only [b, if_neg (by omega : ¬ 2 * (k + j) + 1 < 2 * k),
      show 2 * (k + j) + 1 - 2 * k = 2 * j + 1 by omega, tail_odd]
  have cross (i j : ℕ) (hi : i < 2 * k) (hj : 2 * k ≤ j) : b i ≠ b j := by
    rw [agree i hi]
    rcases hj.eq_or_lt with rfl | hj
    · rw [at_start]
      exact hfresh _ hi
    · simp only [b, if_neg (show ¬ j < 2 * k by omega)]
      exact ne_of_lt ((bounded i hi).trans_lt (tail_large _ (by omega)))
  refine ⟨b, ⟨?_, ?_, ?_⟩, agree, at_start⟩
  · intro i
    by_cases hi : i < 2 * k
    · rw [agree i hi]
      exact ha.1 i
    · simpa only [b, if_neg hi] using
        (show 0 < tail (i - 2 * k) by
          have ht := tail_mono.monotone (Nat.zero_le (i - 2 * k))
          rw [tail_zero] at ht
          exact hm.trans_le ht)
  · intro i j hij
    by_cases hi : i < 2 * k
    · by_cases hj : j < 2 * k
      · rw [agree i hi, agree j hj] at hij
        exact ha.2.1 hij
      · exact (cross i j hi (by omega) hij).elim
    · by_cases hj : j < 2 * k
      · exact (cross j i hj (by omega) hij.symm).elim
      · simp only [b, if_neg hi, if_neg hj] at hij
        have := tail_mono.injective hij
        omega
  · have matched (j : ℕ) : input b (k + j) = output b (k + j) ++ (s j).pending := by
      induction j with
      | zero =>
        obtain ⟨hi, ho⟩ := prefixes_congr k agree
        have hs : (s 0).pending = d := rfl
        simpa only [Nat.add_zero, hi, ho, hs] using hinit
      | succ j ih =>
        rw [show k + (j + 1) = (k + j) + 1 by omega, input, output, ih, b_even, b_odd]
        have h := advance_match (s j) (p j)
        rw [← next_state] at h
        simpa only [List.append_assoc] using congrArg (output b (k + j) ++ ·) h
    intro n
    by_cases hn : n ≤ k
    · obtain ⟨hi, ho⟩ := prefixes_congr n (fun i hi => agree i (by omega))
      rw [hi, ho]
      exact ha.2.2 n
    · obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
      exact ⟨(s j).pending, (matched j).symm⟩

theorem surjective_positive (a : ℕ → ℕ) (ha : IsLexEarliest a) (m : ℕ) (hm : 0 < m) :
    ∃ i, a i = m := by
  by_contra! absent
  have exists_large : ∃ k, 0 < k ∧ m < a (2 * k) := by
    by_contra! h
    let f : ℕ → Fin (m + 1) := fun i => ⟨a (2 * (i + 1)), by have := h (i + 1) (by omega); omega⟩
    have hfinite := Finite.of_injective f (fun i j hij => by
      have he := ha.1.2.1 (congrArg Fin.val hij)
      omega)
    exact Infinite.not_finite hfinite
  obtain ⟨k, hk, hlarge⟩ := exists_large
  obtain ⟨b, hb, agree, at_start⟩ := replace_first ha.1 hk hm (fun i _ => absent i)
  have hle := ha.2 b hb (2 * k) agree
  omega

end OMA.P_oeis_a340348

theorem OMA.solution : type_of% @OMA.S_oeis_a340348.main := by
  exact OMA.P_oeis_a340348.surjective_positive
