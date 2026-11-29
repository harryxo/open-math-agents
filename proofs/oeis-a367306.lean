import OMAStatements.S_oeis_a367306
import Mathlib

noncomputable section

namespace OMA.P_oeis_a367306

open OMA.S_oeis_a367306

private theorem val_append (w v : List Bool) :
    val (w ++ v) = val v + 2 ^ v.length * val w := by
  simp only [val, List.reverse_append, List.map_append, Nat.ofDigits_append, List.length_map,
    List.length_reverse]

private theorem val_cons (b : Bool) (w : List Bool) :
    val (b :: w) = val w + 2 ^ w.length * b.toNat := by
  simpa [val] using val_append [b] w

private theorem val_nil : val [] = 0 := rfl

private theorem val_replicate_false (k : ℕ) : val (List.replicate k false) = 0 := by
  simp [val, Nat.ofDigits_replicate_zero]

private theorem val_bound (w : List Bool) : val w < 2 ^ w.length := by
  simpa only [val, List.length_map, List.length_reverse] using
    Nat.ofDigits_lt_base_pow_length (by decide : 1 < 2)
    (show ∀ d ∈ List.map Bool.toNat w.reverse, d < 2 from by
      simp only [List.mem_map]
      rintro _ ⟨b, _, rfl⟩
      cases b <;> decide)

private theorem val_bits (n : ℕ) : val (bits n) = n := by
  unfold val bits
  rw [List.map_reverse (f := fun d : ℕ => d == 1), List.reverse_reverse, List.map_map]
  have he : (Nat.digits 2 n).map (Bool.toNat ∘ (fun d => d == 1)) = Nat.digits 2 n := by
    conv_rhs => rw [← List.map_id (Nat.digits 2 n)]
    apply List.map_congr_left
    intro d hd
    have := Nat.digits_lt_base (by decide : 1 < 2) hd
    interval_cases d <;> rfl
  rw [he, Nat.ofDigits_digits]

private theorem bits_canon (n : ℕ) : Canon (bits n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Canon, bits]
  · right
    unfold bits
    have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
    have hlast := Nat.getLast_digit_ne_zero 2 hn.ne'
    have hbound := Nat.digits_lt_base (by decide : 1 < 2) (List.getLast_mem hne)
    have : (Nat.digits 2 n).getLast hne = 1 := by omega
    simp [List.head?_reverse, List.getLast?_eq_getLast_of_ne_nil hne, this]

private theorem canon_parts {w : List Bool} (h : Canon w) : w = [] ∨ ∃ u, w = true :: u := by
  cases w with
  | nil => exact Or.inl rfl
  | cons b u =>
    cases b
    · simp [Canon] at h
    · exact Or.inr ⟨u, rfl⟩

private theorem bits_val {w : List Bool} (hw : Canon w) : bits (val w) = w := by
  rcases canon_parts hw with rfl | ⟨u, rfl⟩
  · simp [bits, val]
  · have hd : Nat.digits 2 (val (true :: u)) = (true :: u).reverse.map Bool.toNat := by
      apply Nat.digits_ofDigits 2 (by decide)
      · simp only [List.mem_map]
        rintro _ ⟨b, _, rfl⟩
        cases b <;> decide
      · intro h
        simp
    simp only [bits, hd, List.map_reverse, List.reverse_reverse, List.map_map]
    have hfun : (fun d : ℕ => d == 1) ∘ Bool.toNat = id := by
      funext d
      cases d <;> rfl
    rw [hfun, List.map_id]

private def stretch : List Bool → List Bool
  | [] => []
  | true :: w => true :: stretch w
  | false :: w => false :: true :: stretch w

private theorem stretch_append (w v : List Bool) :
    stretch (w ++ v) = stretch w ++ stretch v := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [stretch, ih]

private theorem T_length (w : List Bool) : (T w).length = (stretch w).length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [T, stretch] at ih ⊢ <;> omega

private theorem T_canon {w : List Bool} (h : Canon w) : Canon (T w) := by
  rcases canon_parts h with rfl | ⟨u, rfl⟩ <;> simp [T, Canon]

private theorem stretch_canon {w : List Bool} (h : Canon w) : Canon (stretch w) := by
  rcases canon_parts h with rfl | ⟨u, rfl⟩ <;> simp [stretch, Canon]

private theorem val_canon_ge {w : List Bool} (h : Canon w) (hne : w ≠ []) :
    2 ^ (w.length - 1) ≤ val w := by
  rcases canon_parts h with e | ⟨u, rfl⟩
  · exact (hne e).elim
  · simp only [List.length_cons, Nat.add_sub_cancel, val_cons, Bool.toNat_true, mul_one]
    omega

private theorem val_lt_of_length_lt {w v : List Bool} (hv : Canon v)
    (hlt : w.length < v.length) : val w < val v := by
  have hne : v ≠ [] := by rintro rfl; simp at hlt
  exact (val_bound w).trans_le
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans (val_canon_ge hv hne))

private theorem val_cons_lt {w v : List Bool} (h : w.length = v.length) :
    val (false :: w) < val (true :: v) := by
  simp only [val_cons, Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero]
  rw [← h]
  have := val_bound w
  omega

private theorem val_shared_head {w v : List Bool} (b : Bool) (h : w.length = v.length) :
    val (b :: w) < val (b :: v) ↔ val w < val v := by simp [val_cons, h]

private theorem equal_weight_order (w v x y : List Bool)
    (h₁ : (w ++ x).length = (v ++ y).length)
    (h₂ : (stretch w).length = (stretch v).length)
    (hne : w ≠ v) :
    val (w ++ x) < val (v ++ y) ↔ val (stretch w) < val (stretch v) := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact (hne rfl).elim
    | cons b v => cases b <;> simp [stretch] at h₂
  | cons b w ih =>
    cases v with
    | nil => cases b <;> simp [stretch] at h₂
    | cons c v =>
      have ht : (w ++ x).length = (v ++ y).length := by simpa using h₁
      cases b <;> cases c
      · simp only [stretch, List.length_cons] at h₂
        have hp : (stretch w).length = (stretch v).length := by omega
        rw [List.cons_append, List.cons_append, val_shared_head _ ht]
        simp only [stretch]
        rw [val_shared_head _ (by simp [hp]), val_shared_head _ hp]
        exact ih v ht hp (fun e => hne (by rw [e]))
      · exact iff_of_true (val_cons_lt ht) (val_cons_lt (by simpa [stretch] using h₂))
      · exact iff_of_false (not_lt_of_gt (val_cons_lt ht.symm))
          (not_lt_of_gt (val_cons_lt (by simpa [stretch] using h₂.symm)))
      · simp only [stretch, List.length_cons] at h₂
        have hp : (stretch w).length = (stretch v).length := by omega
        rw [List.cons_append, List.cons_append, val_shared_head _ ht]
        simp only [stretch]
        rw [val_shared_head _ hp]
        exact ih v ht hp (fun e => hne (by rw [e]))

private theorem stretch_order {w v : List Bool} (hw : Canon w) (hv : Canon v) :
    val (T w) < val (T v) ↔ val (stretch w) < val (stretch v) := by
  by_cases e : w = v
  · subst v
    simp
  rcases lt_trichotomy (stretch w).length (stretch v).length with h | h | h
  · exact iff_of_true (val_lt_of_length_lt (T_canon hv) (by rw [T_length, T_length]; omega))
      (val_lt_of_length_lt (stretch_canon hv) h)
  · have hlen : (T w).length = (T v).length := by simp only [T_length, h]
    have hlen' :
        (w ++ ([true] ++ List.replicate (w.count false) false)).length =
        (v ++ ([true] ++ List.replicate (v.count false) false)).length := by
      simpa only [T, List.append_assoc] using hlen
    simpa only [T, List.append_assoc] using equal_weight_order w v
      ([true] ++ List.replicate (w.count false) false)
      ([true] ++ List.replicate (v.count false) false) hlen' h e
  · exact iff_of_false (not_lt_of_gt
      (val_lt_of_length_lt (T_canon hw) (by rw [T_length, T_length]; omega)))
      (not_lt_of_gt (val_lt_of_length_lt (stretch_canon hw) h))

private theorem T_val (w : List Bool) :
    val (T w) = (2 * val w + 1) * 2 ^ (w.count false) := by
  rw [T, val_append, val_replicate_false, val_append]
  have h : val [true] = 1 := rfl
  simp [h, Nat.mul_comm, Nat.add_comm]

private theorem strip_T (n k : ℕ) : strip ((2 * n + 1) * 2 ^ k - 1) = n := by
  induction k with
  | zero =>
    have e : (2 * n + 1) * 2 ^ 0 - 1 = 2 * n := by omega
    rw [e, strip]
    simp
  | succ k ih =>
    let m := (2 * n + 1) * 2 ^ k
    have hp : 0 < m := by dsimp [m]; positivity
    rw [pow_succ, ← Nat.mul_assoc]
    change strip (m * 2 - 1) = n
    have hdiv : (m * 2 - 1) / 2 = m - 1 := by omega
    conv_lhs => rw [strip]
    split
    · omega
    · rw [hdiv]
      exact ih

private theorem strip_val_T (w : List Bool) : strip (val (T w) - 1) = val w := by
  rw [T_val, strip_T]

private inductive Good : ℕ → Prop
  | one : Good 1
  | oneBit {v} : Good v → Good (2 * v + 1)
  | zeroBit {v} : Good v → Good (4 * v + 1)

private theorem good_odd {v : ℕ} (h : Good v) : v % 2 = 1 := by
  cases h <;> omega

private theorem stretch_snoc_one (w : List Bool) :
    val (stretch (w ++ [true])) = 2 * val (stretch w) + 1 := by
  rw [stretch_append, val_append]
  change 1 + 2 * val (stretch w) = _
  omega

private theorem stretch_snoc_zero (w : List Bool) :
    val (stretch (w ++ [false])) = 4 * val (stretch w) + 1 := by
  rw [stretch_append, val_append]
  change 1 + 4 * val (stretch w) = _
  omega

private theorem good_stretch {w : List Bool} (hw : Canon w) (hne : w ≠ []) :
    Good (val (stretch w)) := by
  induction w using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton w b ih =>
    cases w with
    | nil =>
      cases b <;> simp [Canon] at hw
      exact Good.one
    | cons a w =>
      have hp : Canon (a :: w) := by simpa [Canon] using hw
      have hg := ih hp (by simp)
      cases b
      · simpa only [stretch_snoc_zero] using Good.zeroBit hg
      · simpa only [stretch_snoc_one] using Good.oneBit hg

private theorem stretch_of_good {v : ℕ} (h : Good v) :
    ∃ w, Canon w ∧ w ≠ [] ∧ val (stretch w) = v := by
  induction h with
  | one => exact ⟨[true], Or.inr rfl, by simp, rfl⟩
  | @oneBit v h ih =>
    obtain ⟨w, hw, hne, hv⟩ := ih
    refine ⟨w ++ [true], ?_, by simp, ?_⟩
    · rcases canon_parts hw with rfl | ⟨u, rfl⟩
      · exact (hne rfl).elim
      · exact Or.inr rfl
    · rw [stretch_snoc_one, hv]
  | @zeroBit v h ih =>
    obtain ⟨w, hw, hne, hv⟩ := ih
    refine ⟨w ++ [false], ?_, by simp, ?_⟩
    · rcases canon_parts hw with rfl | ⟨u, rfl⟩
      · exact (hne rfl).elim
      · exact Or.inr rfl
    · rw [stretch_snoc_zero, hv]

private def P (k : ℕ) : Prop := k = 0 ∨ Good k

private theorem balanced_inf : (Set.ofPred balanced).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  refine ⟨val (T (bits (n + 1))), ⟨bits (n + 1), bits_canon _, rfl⟩, ?_⟩
  rw [T_val, val_bits]
  have hp : 1 ≤ 2 ^ ((bits (n + 1)).count false) := by
    exact Nat.pos_of_ne_zero (by positivity)
  nlinarith

private theorem P_inf : (Set.ofPred P).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  have h : ∀ m, ∃ u, Good u ∧ m < u := by
    intro m
    induction m with
    | zero => exact ⟨1, Good.one, by decide⟩
    | succ m ih =>
      obtain ⟨u, hu, hlt⟩ := ih
      exact ⟨2 * u + 1, Good.oneBit hu, by omega⟩
  obtain ⟨u, hu, hn⟩ := h n
  exact ⟨u, Or.inr hu, hn⟩

private def F (n : ℕ) : ℕ := val (stretch (bits (sourceA n)))

private theorem sourceA_spec (n : ℕ) :
    Nat.nth balanced n = val (T (bits (sourceA n))) := by
  obtain ⟨w, hw, he⟩ := Nat.nth_mem_of_infinite balanced_inf n
  have hsource : sourceA n = val w := by rw [sourceA, ← he, strip_val_T]
  rw [hsource, bits_val hw, he]

private theorem F_strict : StrictMono F := by
  intro i j hij
  apply (stretch_order (bits_canon _) (bits_canon _)).1
  rw [← sourceA_spec, ← sourceA_spec]
  exact Nat.nth_strictMono balanced_inf hij

private theorem F_range : Set.range F = Set.ofPred P := by
  ext v
  constructor
  · rintro ⟨n, rfl⟩
    by_cases hn : bits (sourceA n) = []
    · exact Or.inl (by simp [F, hn, stretch, val])
    · exact Or.inr (good_stretch (bits_canon _) hn)
  · intro hv
    have h : ∃ w, Canon w ∧ val (stretch w) = v := by
      rcases hv with rfl | hg
      · exact ⟨[], Or.inl rfl, rfl⟩
      · obtain ⟨w, hw, _, he⟩ := stretch_of_good hg
        exact ⟨w, hw, he⟩
    obtain ⟨w, hw, rfl⟩ := h
    obtain ⟨n, _, hn⟩ := Nat.exists_lt_card_nth_eq (show balanced (val (T w)) from ⟨w, hw, rfl⟩)
    refine ⟨n, ?_⟩
    unfold F sourceA
    rw [hn, strip_val_T, bits_val hw]

private theorem F_eq_nth (n : ℕ) : F n = Nat.nth P n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_trichotomy (F n) (Nat.nth P n) with h | h | h
    · have hm : F n ∈ Set.range (Nat.nth P) := by
        rw [Nat.range_nth_of_infinite P_inf, ← F_range]
        exact Set.mem_range_self n
      obtain ⟨i, hi⟩ := hm
      have hil : i < n := (Nat.nth_lt_nth P_inf).1 (by rwa [hi])
      rw [← ih i hil] at hi
      exact ((F_strict hil).ne hi).elim
    · exact h
    · have hm : Nat.nth P n ∈ Set.range F := by
        rw [F_range, ← Nat.range_nth_of_infinite P_inf]
        exact Set.mem_range_self n
      obtain ⟨i, hi⟩ := hm
      have hil : i < n := F_strict.lt_iff_lt.1 (by rwa [hi])
      rw [ih i hil] at hi
      exact ((Nat.nth_strictMono P_inf hil).ne hi).elim

private theorem source_injective : Function.Injective sourceA := by
  intro i j hij
  apply F_strict.injective
  simp [F, hij]

-- The count recurrence for the stretch encoding follows the corresponding argument in A200650.
private theorem good_cases {k : ℕ} (h : Good k) :
    k = 1 ∨ (∃ v, Good v ∧ k = 2 * v + 1) ∨ (∃ v, Good v ∧ k = 4 * v + 1) := by
  cases h with
  | one => exact Or.inl rfl
  | oneBit h => exact Or.inr (Or.inl ⟨_, h, rfl⟩)
  | zeroBit h => exact Or.inr (Or.inr ⟨_, h, rfl⟩)

private theorem good_one_inv {u : ℕ} (h : Good (4 * u + 3)) : Good (2 * u + 1) := by
  rcases good_cases h with e | ⟨v, hv, e⟩ | ⟨v, hv, e⟩
  · omega
  · rwa [show 2 * u + 1 = v by omega]
  · omega

private theorem good_zero_inv {u : ℕ} (hu : 0 < u) (h : Good (4 * u + 1)) : Good u := by
  rcases good_cases h with e | ⟨v, hv, e⟩ | ⟨v, hv, e⟩
  · omega
  · have := good_odd hv
    omega
  · rwa [show u = v by omega]

private noncomputable def countWords (x : ℕ) : ℕ := @Nat.count P (Classical.decPred P) x

private theorem countWords_succ_pos {x : ℕ} (h : P x) : countWords (x + 1) = countWords x + 1 := by
  unfold countWords
  rw [Nat.count_succ, if_pos h]

private theorem countWords_succ_neg {x : ℕ} (h : ¬ P x) : countWords (x + 1) = countWords x := by
  unfold countWords
  rw [Nat.count_succ, if_neg h, Nat.add_zero]

private theorem countWords_zero : countWords 0 = 0 := by
  unfold countWords
  exact @Nat.count_zero P (Classical.decPred P)

private theorem countWords_one : countWords 1 = 1 := by
  rw [countWords_succ_pos (Or.inl rfl), countWords_zero]

private theorem not_P_even {u : ℕ} (hu : 0 < u) : ¬ P (2 * u) := by
  rintro (h | h)
  · omega
  · have := good_odd h
    omega

private theorem P_B_iff {u : ℕ} (hu : 0 < u) : P (4 * u + 1) ↔ P u := by
  constructor
  · rintro (h | h)
    · omega
    · exact Or.inr (good_zero_inv hu h)
  · rintro (h | h)
    · omega
    · exact Or.inr (Good.zeroBit h)

private theorem P_A_iff (u : ℕ) : P (4 * u + 3) ↔ P (2 * u + 1) := by
  constructor
  · rintro (h | h)
    · omega
    · exact Or.inr (good_one_inv h)
  · rintro (h | h)
    · omega
    · have := Good.oneBit h
      rw [show 2 * (2 * u + 1) + 1 = 4 * u + 3 by omega] at this
      exact Or.inr this

private theorem count_rec : ∀ x : ℕ, 2 ≤ x → countWords x = countWords (x / 2) + countWords ((x + 2) / 4) := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base =>
    have h := countWords_succ_pos (Or.inr Good.one : P 1)
    rw [countWords_one] at h
    show countWords 2 = countWords 1 + countWords 1
    rw [countWords_one]
    exact h
  | succ x hx ih =>
    obtain ⟨u, hu⟩ : ∃ u, x = 4 * u ∨ x = 4 * u + 1 ∨ x = 4 * u + 2 ∨ x = 4 * u + 3 :=
      ⟨x / 4, by omega⟩
    rcases hu with rfl | rfl | rfl | rfl
    · rw [countWords_succ_neg (by rw [show 4 * u = 2 * (2 * u) by omega]; exact not_P_even (by omega)),
        show (4 * u + 1) / 2 = 4 * u / 2 by omega, show (4 * u + 1 + 2) / 4 = (4 * u + 2) / 4 by omega]
      exact ih
    · rw [show (4 * u + 1) / 2 = 2 * u by omega, show (4 * u + 1 + 2) / 4 = u by omega] at ih
      rw [show (4 * u + 1 + 1) / 2 = 2 * u + 1 by omega, show (4 * u + 1 + 1 + 2) / 4 = u + 1 by omega,
        countWords_succ_neg (not_P_even (by omega : 0 < u))]
      by_cases hp : P u
      · rw [countWords_succ_pos ((P_B_iff (by omega)).2 hp), countWords_succ_pos hp, ih]
        omega
      · rw [countWords_succ_neg (fun h => hp ((P_B_iff (by omega)).1 h)), countWords_succ_neg hp, ih]
    · rw [countWords_succ_neg (by rw [show 4 * u + 2 = 2 * (2 * u + 1) by omega]; exact not_P_even (by omega)),
        show (4 * u + 2 + 1) / 2 = (4 * u + 2) / 2 by omega,
        show (4 * u + 2 + 1 + 2) / 4 = (4 * u + 2 + 2) / 4 by omega]
      exact ih
    · rw [show (4 * u + 3) / 2 = 2 * u + 1 by omega, show (4 * u + 3 + 2) / 4 = u + 1 by omega] at ih
      rw [show (4 * u + 3 + 1) / 2 = 2 * u + 1 + 1 by omega,
        show (4 * u + 3 + 1 + 2) / 4 = u + 1 by omega]
      by_cases hp : P (2 * u + 1)
      · rw [countWords_succ_pos ((P_A_iff u).2 hp), countWords_succ_pos hp, ih]
        omega
      · rw [countWords_succ_neg (fun h => hp ((P_A_iff u).1 h)), countWords_succ_neg hp, ih]

private theorem countWords_A {v : ℕ} (hv : Good v) : countWords (2 * v + 1) = countWords v + countWords ((v + 1) / 2) := by
  have := good_odd hv
  rw [count_rec _ (by omega), show (2 * v + 1) / 2 = v by omega,
    show (2 * v + 1 + 2) / 4 = (v + 1) / 2 by omega]

private theorem countWords_half_A {v : ℕ} (hv : Good v) : countWords ((2 * v + 1 + 1) / 2) = countWords v + 1 := by
  rw [show (2 * v + 1 + 1) / 2 = v + 1 by omega]
  exact countWords_succ_pos (Or.inr hv)

private theorem countWords_half_B {v : ℕ} (hv : Good v) : countWords ((4 * v + 1 + 1) / 2) = countWords v + countWords ((v + 1) / 2) := by
  rw [show (4 * v + 1 + 1) / 2 = 2 * v + 1 by omega]
  exact countWords_A hv

private theorem countWords_B {v : ℕ} (hv : Good v) : countWords (4 * v + 1) = 2 * countWords v + countWords ((v + 1) / 2) := by
  have := good_odd hv
  rw [count_rec _ (by omega), show (4 * v + 1) / 2 = 2 * v by omega,
    show (4 * v + 1 + 2) / 4 = v by omega, count_rec _ (by omega : 2 ≤ 2 * v),
    show 2 * v / 2 = v by omega, show (2 * v + 2) / 4 = (v + 1) / 2 by omega]
  omega

private abbrev RankState := ℕ × ℕ

private def base : RankState := (1, 2)

private def oneStep (v : RankState) : RankState := (v.2, v.1 + v.2 + 1)

private def zeroStep (v : RankState) : RankState := (v.1 + v.2, v.1 + 2 * v.2)

private def rankStep (v : RankState) (b : Bool) : RankState :=
  if b then oneStep v else zeroStep v

private def rank (v : RankState) : ℕ := v.1 + 1

private theorem state_counts (w : List Bool) :
    let v := val (stretch (true :: w))
    let s := w.foldl rankStep base
    countWords v = s.1 ∧ countWords v + countWords ((v + 1) / 2) = s.2 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨countWords_one, by change countWords 1 + countWords 1 = 2; rw [countWords_one]⟩
  | append_singleton w b ih =>
    have hg : Good (val (stretch (true :: w))) :=
      good_stretch (Or.inr rfl) (by simp)
    change countWords (val (stretch (true :: w))) = _ ∧ _ at ih
    have hform : true :: (w ++ [b]) = (true :: w) ++ [b] := rfl
    dsimp only
    rw [hform, List.foldl_append]
    cases b
    · rw [stretch_snoc_zero, countWords_B hg, countWords_half_B hg]
      simp [rankStep, zeroStep]
      omega
    · rw [stretch_snoc_one, countWords_A hg, countWords_half_A hg]
      simp [rankStep, oneStep]
      omega

private theorem source_rank (n : ℕ) : inverseA n = countWords (val (stretch (bits n))) := by
  let w := bits n
  have hw : Canon w := bits_canon _
  obtain ⟨k, _, hk⟩ := Nat.exists_lt_card_nth_eq (show balanced (val (T w)) from ⟨w, hw, rfl⟩)
  have hsrc : sourceA k = n := by rw [sourceA, hk, strip_val_T, val_bits]
  have hinv : inverseA n = k := by
    rw [← hsrc]
    exact Function.leftInverse_invFun source_injective k
  have hrank : countWords (val (stretch w)) = k := by
    have hf : F k = val (stretch w) := by unfold F; rw [hsrc]
    rw [← hf, F_eq_nth]
    exact @Nat.count_nth_of_infinite P (Classical.decPred P) P_inf k
  exact hinv.trans hrank.symm

private theorem phi_sq : phi * phi = phi + 1 := by
  unfold phi
  rw [← pow_two]
  exact Real.goldenRatio_sq

private theorem phi_bounds : (8 : ℝ) / 5 < phi ∧ phi < 81 / 50 := by
  have h : 1 < phi := Real.one_lt_goldenRatio
  constructor
  · by_contra! hn
    nlinarith [phi_sq, mul_nonneg (sub_nonneg.2 hn) (show 0 ≤ phi + 3 / 5 by linarith)]
  · by_contra! hn
    nlinarith [phi_sq, mul_nonneg (sub_nonneg.2 hn) (show 0 ≤ phi + 31 / 50 by linarith)]

private abbrev contraction : ℝ := 2 - phi
private abbrev low : ℝ := (phi - 1) / 2
private abbrev high : ℝ := phi / 2

private theorem low_pos : 0 < low := by
  dsimp only [low]
  linarith [phi_bounds.1]

private theorem high_lt_one : high < 1 := by
  dsimp only [high]
  linarith [phi_bounds.2]

private theorem threshold_lt_low : phi - 3 / 2 < low := by
  dsimp only [low]
  linarith [phi_bounds.2]

private theorem threshold_lt_high : phi - 3 / 2 < high := by
  dsimp only [high]
  linarith [phi_bounds.2]

private def err (v : RankState) : ℝ := (v.2 : ℝ) - phi * (v.1 : ℝ)

private theorem err_one (v : RankState) : err (oneStep v) = 1 - (phi - 1) * err v := by
  simp only [err, oneStep, Nat.cast_add, Nat.cast_one]
  linear_combination -(v.1 : ℝ) * phi_sq

private theorem err_zero (v : RankState) : err (zeroStep v) = contraction * err v := by
  simp only [err, zeroStep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination -(v.1 : ℝ) * phi_sq

private theorem contract_high : contraction * high = low := by
  linear_combination -phi_sq / 2

private theorem contract_low : contraction * low = phi - 3 / 2 := by
  linear_combination -phi_sq / 2

private theorem err_one_regular (v : RankState) (ha : low < err v) (hb : err v < high) :
    low < err (oneStep v) ∧ err (oneStep v) < high := by
  rw [err_one]
  have ⟨h₁, h₂⟩ := phi_bounds
  have hpos : 0 < phi - 1 := by linarith
  have hl := mul_lt_mul_of_pos_left ha hpos
  have hu := mul_lt_mul_of_pos_left hb hpos
  dsimp only [low, high] at *
  constructor <;> nlinarith [phi_sq]

private theorem err_one_high (v : RankState) (ha : 0 < err v) (hb : err v < low) :
    high < err (oneStep v) ∧ err (oneStep v) < 1 := by
  rw [err_one]
  have ⟨h₁, h₂⟩ := phi_bounds
  have hpos : 0 < phi - 1 := by linarith
  have hl := mul_lt_mul_of_pos_left ha hpos
  have hu := mul_lt_mul_of_pos_left hb hpos
  dsimp only [low, high] at *
  constructor <;> nlinarith [phi_sq]

private theorem err_one_reset (v : RankState) (ha : high < err v) (hb : err v < 1) :
    low < err (oneStep v) ∧ err (oneStep v) < high := by
  rw [err_one]
  have ⟨h₁, h₂⟩ := phi_bounds
  have hpos : 0 < phi - 1 := by linarith
  have hl := mul_lt_mul_of_pos_left ha hpos
  have hu := mul_lt_mul_of_pos_left hb hpos
  dsimp only [low, high] at *
  constructor <;> nlinarith [phi_sq]

private theorem err_zero_reset (v : RankState) (ha : high < err v) (hb : err v < 1) :
    low < err (zeroStep v) ∧ err (zeroStep v) < high := by
  rw [err_zero]
  have ⟨h₁, h₂⟩ := phi_bounds
  have hpos : 0 < contraction := by linarith
  have hl := mul_lt_mul_of_pos_left ha hpos
  have hu := mul_lt_mul_of_pos_left hb hpos
  rw [contract_high] at hl
  simp only [mul_one] at hu
  dsimp only [high, contraction] at hu ⊢
  constructor <;> linarith

private theorem near_rank (v : RankState) (ha : phi - 3 / 2 < err v) (hb : err v < 1) :
    near (rank v) = rank (oneStep v) := by
  have ⟨h₁, h₂⟩ := phi_bounds
  unfold near
  apply (Nat.floor_eq_iff' (show rank (oneStep v) ≠ 0 by simp [rank])).2
  simp only [rank, oneStep, Nat.cast_add, Nat.cast_one]
  unfold err at ha hb
  constructor <;> nlinarith

private theorem near_rank_extra (v : RankState) (ha : 0 < err v) (hb : err v ≤ phi - 3 / 2) :
    near (rank v) = rank (oneStep v) + 1 := by
  have ⟨h₁, h₂⟩ := phi_bounds
  unfold near
  apply (Nat.floor_eq_iff' (show rank (oneStep v) + 1 ≠ 0 by simp)).2
  simp only [rank, oneStep, Nat.cast_add, Nat.cast_one]
  unfold err at ha hb
  constructor <;> nlinarith

private theorem far_rank (v : RankState) (ha : 0 < err v) (hb : err v ≤ high) :
    far (rank v) = rank (zeroStep v) := by
  have ⟨h₁, h₂⟩ := phi_bounds
  unfold far
  apply (Nat.floor_eq_iff' (show rank (zeroStep v) ≠ 0 by simp [rank])).2
  simp only [rank, zeroStep, Nat.cast_add, Nat.cast_one]
  unfold err at ha hb
  dsimp only [high] at hb
  constructor <;> nlinarith

private theorem far_rank_one (v : RankState) (ha : 0 < err v) (hb : err v < low) :
    far (rank (oneStep v)) = rank (oneStep (zeroStep v)) := by
  have ⟨h₁, h₂⟩ := phi_bounds
  have ⟨hl, hu⟩ := err_one_high v ha hb
  unfold far
  apply (Nat.floor_eq_iff' (show rank (oneStep (zeroStep v)) ≠ 0 by simp [rank])).2
  simp only [err, oneStep, Nat.cast_add, Nat.cast_one, high] at hl hu
  simp only [rank, oneStep, zeroStep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  constructor <;> nlinarith

private def zeros : ℕ → RankState → RankState
  | 0, v => v
  | k + 1, v => zeroStep (zeros k v)

private theorem zeros_err (k : ℕ) (v : RankState) (h : 0 < err v) :
    0 < err (zeros k v) ∧ err (zeros k v) ≤ err v := by
  induction k with
  | zero => exact ⟨h, le_rfl⟩
  | succ k ih =>
    have ⟨h₁, h₂⟩ := phi_bounds
    have hpos : 0 < contraction := by linarith
    have hle : contraction ≤ 1 := by linarith
    rw [zeros, err_zero]
    exact ⟨mul_pos hpos ih.1, (mul_le_of_le_one_left ih.1.le hle).trans ih.2⟩

private theorem zeros_err_low (k : ℕ) (v : RankState) (ha : 0 < err v) (hb : err v < high) :
    err (zeros (k + 1) v) < low := by
  have ⟨h₁, h₂⟩ := phi_bounds
  rw [zeros, err_zero, ← contract_high]
  exact mul_lt_mul_of_pos_left ((zeros_err k v ha).2.trans_lt hb) (by linarith)

private theorem eval_append (w u : List Bool) (n : ℕ) :
    sEval (w ++ u) n = sEval u (sEval w n) := by
  simp [sEval, List.foldl_append]

private theorem eval_one (n : ℕ) : sEval [true] n = near n := rfl
private theorem eval_zero (n : ℕ) : sEval [false] n = far n := rfl

private theorem replicate_last (k : ℕ) :
    List.replicate (k + 1) false = List.replicate k false ++ [false] := by
  simp [List.replicate_add]

private theorem eval_zeros (k : ℕ) (v : RankState) (ha : 0 < err v) (hb : err v ≤ high) :
    sEval (List.replicate k false) (rank v) = rank (zeros k v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [replicate_last, eval_append, eval_zero, ih, zeros]
    obtain ⟨hk, hle⟩ := zeros_err k v ha
    exact far_rank _ hk (hle.trans hb)

private theorem eval_shifted (k : ℕ) (v : RankState) (ha : low < err v) (hb : err v < high) :
    sEval (false :: true :: List.replicate k false) (rank v) =
      rank (oneStep (zeros (k + 1) v)) := by
  have ⟨h₁, h₂⟩ := phi_bounds
  have hv : 0 < err v := low_pos.trans ha
  induction k with
  | zero =>
    change near (far (rank v)) = rank (oneStep (zeroStep v))
    rw [far_rank v hv hb.le]
    apply near_rank
    · rw [err_zero, ← contract_low]
      exact mul_lt_mul_of_pos_left ha (by linarith)
    · have hh := zeros_err 1 v hv
      change 0 < err (zeroStep v) ∧ err (zeroStep v) ≤ err v at hh
      exact hh.2.trans_lt (hb.trans high_lt_one)
  | succ k ih =>
    rw [replicate_last]
    change sEval ((false :: true :: List.replicate k false) ++ [false]) (rank v) = _
    rw [eval_append, eval_zero, ih, zeros]
    apply far_rank_one
    · exact (zeros_err (k + 1) v hv).1
    · exact zeros_err_low k v hv hb

private theorem eval_moved_extra (k : ℕ) (v : RankState) (ha : low < err v) (hb : err v < high) :
    sEval (List.replicate (k + 2) false ++ [true]) (rank v) =
      rank (zeroStep (oneStep (zeros (k + 1) v))) := by
  have ⟨h₁, h₂⟩ := phi_bounds
  have hv : 0 < err v := low_pos.trans ha
  rw [eval_append, eval_one, eval_zeros _ _ hv hb.le]
  rw [near_rank_extra _ (zeros_err (k + 2) v hv).1]
  · rw [zeros]
    simp only [rank, oneStep, zeroStep]
    omega
  · rw [show k + 2 = (k + 1) + 1 by omega, zeros, err_zero, ← contract_low]
    exact (mul_lt_mul_of_pos_left (zeros_err_low k v hv hb) (by linarith)).le

private theorem move_rank (w : List Bool) (k : ℕ) (v : RankState)
    (ha : low < err v) (hb : err v < high) :
    sEval (moveAux k w) (rank v) = rank (w.foldl rankStep (zeros k v)) := by
  have ⟨h₁, h₂⟩ := phi_bounds
  have hv : 0 < err v := low_pos.trans ha
  cases w with
  | nil =>
    rw [moveAux]
    exact eval_zeros k v hv hb.le
  | cons b w =>
    cases b
    · rw [moveAux]
      exact move_rank w (k + 1) v ha hb
    · cases k with
      | zero =>
        have hr := err_one_regular v ha hb
        rw [moveAux]
        change sEval (moveAux 0 w) (near (rank v)) = rank (w.foldl rankStep (oneStep v))
        rw [near_rank _ (threshold_lt_low.trans ha) (hb.trans high_lt_one)]
        exact move_rank w 0 (oneStep v) hr.1 hr.2
      | succ k =>
        cases w with
        | nil =>
          rw [moveAux]
          swap
          · simp
          simpa only [List.append_nil, moveAux, List.replicate_zero, List.foldl_cons,
            List.foldl_nil, rankStep, if_true] using eval_shifted k v ha hb
        | cons b w =>
          cases b
          · have hg := err_one_high _ (zeros_err (k + 1) v hv).1 (zeros_err_low k v hv hb)
            have hr := err_zero_reset _ hg.1 hg.2
            rw [moveAux]
            have e : List.replicate (k + 2) false ++ true :: moveAux 0 w =
                (List.replicate (k + 2) false ++ [true]) ++ moveAux 0 w := by simp
            rw [e, eval_append, eval_moved_extra k v ha hb]
            exact move_rank w 0 (zeroStep (oneStep (zeros (k + 1) v))) hr.1 hr.2
          · have hg := err_one_high _ (zeros_err (k + 1) v hv).1 (zeros_err_low k v hv hb)
            have hr := err_one_reset _ hg.1 hg.2
            rw [moveAux]
            swap
            · simp
            have e : false :: true :: List.replicate k false ++ moveAux 0 (true :: w) =
                (false :: true :: List.replicate k false) ++ moveAux 0 (true :: w) := rfl
            rw [e, eval_append, eval_shifted k v ha hb, moveAux]
            change sEval (moveAux 0 w) (near (rank (oneStep (zeros (k + 1) v)))) =
              rank (w.foldl rankStep (oneStep (oneStep (zeros (k + 1) v))))
            rw [near_rank _ (threshold_lt_high.trans hg.1) hg.2]
            exact move_rank w 0 (oneStep (oneStep (zeros (k + 1) v))) hr.1 hr.2
termination_by w.length
decreasing_by all_goals simp_wf

private theorem near_strict : StrictMono near := by
  intro x y h
  have ⟨h₁, h₂⟩ := phi_bounds
  have hxy : (x : ℝ) + 1 ≤ y := by exact_mod_cast (show x + 1 ≤ y by omega)
  have hx := Nat.floor_le (show 0 ≤ phi * (x : ℝ) + 1 / 2 by positivity)
  have hh := mul_le_mul_of_nonneg_left hxy (show 0 ≤ phi by nlinarith)
  change near x + 1 ≤ near y
  unfold near
  apply Nat.le_floor
  push_cast
  nlinarith

private theorem far_strict {x y : ℕ} (hx : 1 ≤ x) (h : x < y) : far x < far y := by
  have ⟨h₁, h₂⟩ := phi_bounds
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hxy : (x : ℝ) + 1 ≤ y := by exact_mod_cast (show x + 1 ≤ y by omega)
  have hh := mul_le_mul_of_nonneg_left hxy (show 0 ≤ phi + 1 by nlinarith)
  have hxx := mul_le_mul_of_nonneg_left hx' (show 0 ≤ phi + 1 by nlinarith)
  have hfloor := Nat.floor_le (show 0 ≤ (phi + 1) * (x : ℝ) - phi / 2 by nlinarith)
  change far x + 1 ≤ far y
  unfold far
  apply Nat.le_floor
  push_cast
  nlinarith

private theorem near_grows {x : ℕ} (hx : 1 ≤ x) : x < near x := by
  have ⟨h₁, h₂⟩ := phi_bounds
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have h := mul_le_mul_of_nonneg_left hx' (show 0 ≤ phi - 1 by nlinarith)
  change x + 1 ≤ near x
  unfold near
  apply Nat.le_floor
  push_cast
  nlinarith

private theorem far_grows {x : ℕ} (hx : 2 ≤ x) : x < far x := by
  have ⟨h₁, h₂⟩ := phi_bounds
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have h := mul_le_mul_of_nonneg_left hx' (show 0 ≤ phi by nlinarith)
  change x + 1 ≤ far x
  unfold far
  apply Nat.le_floor
  push_cast
  nlinarith

private theorem near_far_ne {x y : ℕ} (hx : 1 ≤ x) (_hy : 1 ≤ y) : near x ≠ far y := by
  intro e
  have ⟨h₁, h₂⟩ := phi_bounds
  let j := near x
  have hj : j ≠ 0 := by have := near_grows hx; omega
  have hn := (Nat.floor_eq_iff' hj).1 (show near x = j from rfl)
  have hf := (Nat.floor_eq_iff' hj).1 (show far y = j from e.symm)
  have hi : Irrational (phi * (x : ℝ) + 1 / 2) := by
    simpa only [phi, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Real.goldenRatio_irrational.mul_natCast (show x ≠ 0 by omega)).add_ratCast (q := 1 / 2)
  have hm : (j : ℝ) < phi * (x : ℝ) + 1 / 2 := lt_of_le_of_ne hn.1 (hi.ne_nat j).symm
  have ga : 0 < phi - 1 := by linarith
  have co : 0 < contraction := by linarith
  have a := mul_lt_mul_of_pos_left hm ga
  have b := mul_lt_mul_of_pos_left hn.2 ga
  have c := mul_le_mul_of_nonneg_left hf.1 co.le
  have d := mul_lt_mul_of_pos_left hf.2 co
  have eqx : (phi - 1) * (phi * (x : ℝ) + 1 / 2) =
      (x : ℝ) + (phi - 1) / 2 := by
    linear_combination (x : ℝ) * phi_sq
  have eqy : contraction * ((phi + 1) * (y : ℝ) - phi / 2) =
      (y : ℝ) - (phi - 1) / 2 := by
    linear_combination (1 / 2 - (y : ℝ)) * phi_sq
  rw [eqx] at a b
  rw [eqy] at c d
  have hb : (j : ℝ) < (x + y : ℕ) := by push_cast; nlinarith
  have ht : ((x + y : ℕ) : ℝ) < (j + 1 : ℕ) := by push_cast; nlinarith
  exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ (Nat.cast_lt.1 ht))) (Nat.cast_lt.1 hb)

private theorem canon_prefix {w : List Bool} {b : Bool} (h : Canon (w ++ [b])) :
    Canon w := by
  cases w with
  | nil => exact Or.inl rfl
  | cons a w => simpa [Canon] using h

private theorem eval_nonempty {w : List Bool} (h : Canon w) (hne : w ≠ []) :
    1 < sEval w 1 := by
  induction w using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton w b ih =>
    by_cases he : w = []
    · subst w
      cases b
      · simp [Canon] at h
      · exact near_grows (x := 1) le_rfl
    · have hl := ih (canon_prefix h) he
      rw [eval_append]
      cases b
      · exact hl.trans (far_grows (by omega))
      · exact hl.trans (near_grows (by omega))

private theorem eval_pos {w : List Bool} (h : Canon w) : 1 ≤ sEval w 1 := by
  by_cases he : w = []
  · subst w
    exact le_rfl
  · exact (eval_nonempty h he).le

private theorem eval_inj {w u : List Bool} (hw : Canon w) (hu : Canon u)
    (e : sEval w 1 = sEval u 1) : w = u := by
  induction w using List.reverseRecOn generalizing u with
  | nil =>
    by_contra h
    have hl := eval_nonempty hu (Ne.symm h)
    change 1 = _ at e
    omega
  | append_singleton w b ih =>
    induction u using List.reverseRecOn with
    | nil =>
      have hl := eval_nonempty hw (by simp)
      change _ = 1 at e
      omega
    | append_singleton u c _ =>
      have hw' := canon_prefix hw
      have hu' := canon_prefix hu
      have hp := eval_pos hw'
      have hq := eval_pos hu'
      rw [eval_append, eval_append] at e
      cases b <;> cases c
      · rw [eval_zero, eval_zero] at e
        have hEq : sEval w 1 = sEval u 1 := by
          rcases lt_trichotomy (sEval w 1) (sEval u 1) with h | h | h
          · exact ((far_strict hp h).ne e).elim
          · exact h
          · exact ((far_strict hq h).ne e.symm).elim
        rw [ih hw' hu' hEq]
      · exact (near_far_ne hq hp e.symm).elim
      · exact (near_far_ne hp hq e).elim
      · rw [eval_one, eval_one] at e
        rw [ih hw' hu' (near_strict.injective e)]

private theorem decode_injective : Function.Injective decode := by
  intro n m h
  have hb := eval_inj (bits_canon n) (bits_canon m) h
  simpa only [val_bits] using congrArg val hb

private theorem moved_canon (w : List Bool) (h : Canon w) : Canon (moveAux 0 w) := by
  rcases canon_parts h with rfl | ⟨u, rfl⟩
  · simp [moveAux, Canon]
  · simp [moveAux, Canon]

private theorem moved_eval (n : ℕ) : sEval (moveAux 0 (bits n)) 1 = inverseA n + 1 := by
  have hcanon := bits_canon n
  have h := source_rank n
  rcases canon_parts hcanon with e | ⟨w, e⟩
  · rw [e] at h ⊢
    simp [stretch, val, countWords_zero] at h
    simp [moveAux, sEval, h]
  · rw [e] at h ⊢
    have ⟨h₁, h₂⟩ := phi_bounds
    have hnear : near 1 = rank base := by
      unfold near
      apply (Nat.floor_eq_iff' (by decide : rank base ≠ 0)).2
      norm_num [rank, base]
      constructor <;> linarith
    rw [moveAux]
    change sEval (moveAux 0 w) (near 1) = inverseA n + 1
    rw [hnear, move_rank _ 0 _]
    · change (w.foldl rankStep base).1 + 1 = inverseA n + 1
      exact congrArg (· + 1) (h.trans (state_counts w).1).symm
    · norm_num [err, base, low, high]
      linarith
    · norm_num [err, base, low, high]
      linarith

end OMA.P_oeis_a367306

open OMA.S_oeis_a367306 OMA.P_oeis_a367306 in
theorem OMA.solution : type_of% @OMA.S_oeis_a367306.main := by
  intro n
  have h : decode (rearrange n) = inverseA n + 1 := by
    unfold decode rearrange
    rw [bits_val (moved_canon _ (bits_canon n)), moved_eval]
  rw [← h]
  exact (Function.leftInverse_invFun OMA.P_oeis_a367306.decode_injective _).symm
