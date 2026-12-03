import OMAStatements.S_oeis_a322466
import Mathlib

namespace OMA.P_oeis_a322466

open OMA.S_oeis_a322466

private abbrev width (m : ℕ) : ℕ := (digits m).length

private theorem width_pos {m : ℕ} (hm : 0 < m) : 0 < width m := by
  simpa [digits, List.length_pos_iff, Nat.digits_ne_nil_iff_ne_zero] using hm.ne'

private theorem start_succ (a : ℕ → ℕ) (n : ℕ) :
    startOf a (n + 1) = startOf a n + width (a n) := by
  exact Finset.sum_range_succ _ _

private structure State where
  pos : ℕ
  used : Finset ℕ
  requests : Finset (ℕ × ℕ)

private def initial : State := ⟨0, ∅, ∅⟩

private def endPos (s : State) (m : ℕ) : ℕ := s.pos + width m

private def requestPos (s : State) (m : ℕ) : ℕ := endPos s m + (m - 1)

/-- A request specifies the parity at an absolute digit position still to be filled. -/
private def Coherent (s : State) : Prop :=
  (∀ p ∈ s.requests, s.pos ≤ p.1 ∧ p.2 < 2) ∧
  ∀ k b c, (k,b) ∈ s.requests → (k,c) ∈ s.requests → b = c

private def Good (s : State) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ s.used ∧
  (∀ (i : Fin (width m)) b, (s.pos + i.val, b) ∈ s.requests →
    (digits m).get i % 2 = b) ∧
  ∀ b, (requestPos s m, b) ∈ s.requests → m % 2 = b

private def advance (s : State) (m : ℕ) : State :=
  ⟨endPos s m, insert m s.used,
    insert (requestPos s m, m % 2) (s.requests.filter (fun p => endPos s m ≤ p.1))⟩

private theorem coherent_advance {s : State} {m : ℕ} (hs : Coherent s) (hm : Good s m) :
    Coherent (advance s m) := by
  constructor
  · intro p hp
    simp only [advance, Finset.mem_insert, Finset.mem_filter] at hp ⊢
    rcases hp with rfl | ⟨hp, hpos⟩
    · exact ⟨Nat.le_add_right _ _, Nat.mod_lt _ (by decide)⟩
    · exact ⟨hpos, (hs.1 p hp).2⟩
  · intro k b c hb hc
    simp only [advance, Finset.mem_insert, Finset.mem_filter, Prod.mk.injEq] at hb hc
    rcases hb with ⟨rfl, rfl⟩ | ⟨hb, _⟩ <;>
      rcases hc with ⟨hk, hc⟩ | ⟨hc, _⟩
    · exact hc.symm
    · exact hm.2.2.2 c hc
    · subst k
      exact (hm.2.2.2 b hb).symm.trans hc.symm
    · exact hs.2 k b c hb hc

private def digitChoice (s : State) (i : ℕ) (v : Bool) : ℕ :=
  2 + (if (s.pos + i, 1) ∈ s.requests then 1 else 0) + (if v then 2 else 0)

private theorem digitChoice_bounds (s : State) (i : ℕ) (v : Bool) :
    2 ≤ digitChoice s i v ∧ digitChoice s i v < 10 := by
  unfold digitChoice
  split <;> cases v <;> decide

private theorem digitChoice_parity {s : State} (hs : Coherent s) {i b : ℕ}
    (hb : (s.pos + i, b) ∈ s.requests) (v : Bool) : digitChoice s i v % 2 = b := by
  unfold digitChoice
  split
  · rename_i h
    have heq := hs.2 _ _ _ hb h
    subst b
    cases v <;> decide
  · rename_i h
    have hb2 := (hs.1 _ hb).2
    have hb1 : b ≠ 1 := by
      intro heq
      subst b
      exact h hb
    have : b = 0 := by omega
    subst b
    cases v <;> decide

private theorem digitChoice_injective (s : State) (i : ℕ) :
    Function.Injective (digitChoice s i) := by
  intro v w h
  cases v <;> cases w <;> simp [digitChoice] at h ⊢

private def word (s : State) {L : ℕ} (f : Fin L → Bool) : List ℕ :=
  List.ofFn (fun i => digitChoice s i.val (f i))

private def candidate (s : State) {L : ℕ} (f : Fin L → Bool) : ℕ :=
  Nat.ofDigits 10 (word s f).reverse

private theorem candidate_digits (s : State) {L : ℕ} (f : Fin L → Bool) :
    digits (candidate s f) = word s f := by
  have bounds : ∀ v ∈ (word s f).reverse, 2 ≤ v ∧ v < 10 := by
    intro v hv
    rw [List.mem_reverse, word, List.mem_ofFn] at hv
    rcases hv with ⟨i, rfl⟩
    exact digitChoice_bounds s i.val (f i)
  unfold digits candidate
  rw [Nat.digits_ofDigits 10 (by decide) _ (fun v hv => (bounds v hv).2)]
  · simp
  · intro h
    have := (bounds _ (List.getLast_mem h)).1
    omega

private theorem candidate_width (s : State) {L : ℕ} (f : Fin L → Bool) :
    width (candidate s f) = L := by
  change (digits (candidate s f)).length = L
  rw [candidate_digits, word, List.length_ofFn]

private theorem candidate_injective (s : State) (L : ℕ) :
    Function.Injective (candidate s (L := L)) := by
  intro f g h
  have hw : word s f = word s g := by rw [← candidate_digits, h, candidate_digits]
  have hh := List.ofFn_injective hw
  funext i
  exact digitChoice_injective s i.val (congrFun hh i)

private theorem candidate_fits {s : State} (hs : Coherent s) {L : ℕ}
    (f : Fin L → Bool) (i : Fin (width (candidate s f))) (b : ℕ)
    (hb : (s.pos + i.val, b) ∈ s.requests) :
    (digits (candidate s f)).get i % 2 = b := by
  let j : Fin L := ⟨i.val, by simpa only [candidate_width] using i.isLt⟩
  have hi : (digits (candidate s f)).get i = digitChoice s j.val (f j) := by
    simp only [List.get_eq_getElem, candidate_digits, word, List.getElem_ofFn]
    rfl
  rw [hi]
  exact digitChoice_parity hs hb (f j)

/-- There are two digit choices per position, even at positions whose parity is fixed.
Each used value and each existing request can exclude at most one candidate value. -/
private theorem good_with_width {s : State} (hs : Coherent s) {L : ℕ} (hL : 0 < L)
    (hc : s.used.card + s.requests.card < 2 ^ L) :
    ∃ m, Good s m ∧ width m = L := by
  classical
  let blocked := s.used ∪ s.requests.image (fun p => p.1 + 1 - (s.pos + L))
  let options := (Finset.univ : Finset (Fin L → Bool)).image (candidate s)
  have hblocked : blocked.card ≤ s.used.card + s.requests.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hoptions : options.card = 2 ^ L := by
    simp [options, Finset.card_image_of_injective _ (candidate_injective s L)]
  have hnot : ¬ options ⊆ blocked := by
    intro h
    have hcard := (Finset.card_le_card h).trans hblocked
    exact (not_le_of_gt hc) (hoptions ▸ hcard)
  obtain ⟨m, hm, hfree⟩ := Finset.not_subset.mp hnot
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hm
  have hw := candidate_width s f
  have hmpos : 0 < candidate s f := by
    by_contra! hn
    have hz : candidate s f = 0 := Nat.eq_zero_of_le_zero hn
    change (digits (candidate s f)).length = L at hw
    simp [hz, digits] at hw
    omega
  refine ⟨candidate s f, ⟨hmpos, ?_, candidate_fits hs f, ?_⟩, hw⟩
  · intro hm
    exact hfree (Finset.mem_union_left _ hm)
  · intro b hb
    exfalso
    have hval : (requestPos s (candidate s f)) + 1 - (s.pos + L) = candidate s f := by
      unfold requestPos endPos
      omega
    apply hfree
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨_, hb, hval⟩

private theorem good_exists (s : State) (hs : Coherent s) : ∃ m, Good s m := by
  let L := s.used.card + s.requests.card + 1
  have h : s.used.card + s.requests.card < 2 ^ L := by
    have := Nat.lt_two_pow_self (n := s.used.card + s.requests.card)
    exact this.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  obtain ⟨m, hm, _⟩ := good_with_width hs (L := L) (by dsimp [L]; omega) h
  exact ⟨m, hm⟩

private noncomputable def next (s : State) : ℕ := sInf {m | Good s m}

private noncomputable def state : ℕ → State
  | 0 => initial
  | n + 1 => advance (state n) (next (state n))

private noncomputable def a (n : ℕ) : ℕ := next (state n)

private theorem state_succ (n : ℕ) : state (n + 1) = advance (state n) (a n) := rfl

private theorem state_coherent (n : ℕ) : Coherent (state n) := by
  induction n with
  | zero => simp [state, initial, Coherent]
  | succ n ih =>
    rw [state_succ]
    exact coherent_advance ih (Nat.sInf_mem (good_exists _ ih))

private theorem a_good (n : ℕ) : Good (state n) (a n) :=
  Nat.sInf_mem (good_exists _ (state_coherent n))

private theorem a_min {n m : ℕ} (hm : Good (state n) m) : a n ≤ m :=
  Nat.sInf_le hm

private theorem a_pos (n : ℕ) : 0 < a n := (a_good n).1

private theorem state_pos (n : ℕ) : (state n).pos = startOf a n := by
  induction n with
  | zero => simp [state, initial, startOf]
  | succ n ih => rw [state_succ, start_succ]; simp [advance, endPos, ih]

private theorem start_mono {b : ℕ → ℕ} (hb : ∀ i, 0 < b i) :
    StrictMono (startOf b) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [start_succ]
  exact Nat.lt_add_of_pos_right (width_pos (hb i))

private theorem pos_mono : StrictMono (fun n => (state n).pos) := by
  simpa only [state_pos] using start_mono a_pos

private theorem pos_ge (n : ℕ) : n ≤ (state n).pos := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (pos_mono (Nat.lt_succ_self n)))

private theorem used_iff (n m : ℕ) : m ∈ (state n).used ↔ ∃ j < n, a j = m := by
  induction n with
  | zero => simp [state, initial]
  | succ n ih =>
    rw [state_succ]
    change m ∈ insert (a n) (state n).used ↔ _
    rw [Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨j, hj, hjm⟩)
      · exact ⟨n, by omega, rfl⟩
      · exact ⟨j, by omega, hjm⟩
    · rintro ⟨j, hj, hjm⟩
      rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with h | rfl
      · exact Or.inr ⟨j, h, hjm⟩
      · exact Or.inl hjm.symm

private theorem a_inj : Function.Injective a := by
  intro i j h
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim ((a_good j).2.1 ((used_iff j _).mpr ⟨i, hij, h⟩))
  · rfl
  · exact False.elim ((a_good i).2.1 ((used_iff i _).mpr ⟨j, hji, h.symm⟩))

private def target (b : ℕ → ℕ) (j : ℕ) : ℕ := startOf b (j + 1) + (b j - 1)

private theorem requestPos_a (i : ℕ) : requestPos (state i) (a i) = target a i := by
  simp [requestPos, endPos, target, start_succ, state_pos]

private theorem request_iff (n k r : ℕ) :
    (k, r) ∈ (state n).requests ↔
      (state n).pos ≤ k ∧ ∃ j < n, target a j = k ∧ a j % 2 = r := by
  induction n with
  | zero => simp [state, initial]
  | succ n ih =>
    rw [state_succ n]
    simp only [advance, Finset.mem_insert, Prod.mk.injEq, Finset.mem_filter, ih, requestPos_a]
    have hend : endPos (state n) (a n) ≤ target a n := by
      rw [← requestPos_a]
      exact Nat.le_add_right _ _
    have hp' : (state n).pos ≤ endPos (state n) (a n) := Nat.le_add_right _ _
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨⟨_, j, hj, hkj, hrj⟩, hn⟩)
      · exact ⟨hend, n, by omega, rfl, rfl⟩
      · exact ⟨hn, j, by omega, hkj, hrj⟩
    · rintro ⟨hk, j, hj, hjk, hjr⟩
      rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with h | rfl
      · exact Or.inr ⟨⟨hp'.trans hk, j, h, hjk, hjr⟩, hk⟩
      · exact Or.inl ⟨hjk.symm, hjr.symm⟩

private theorem digitAt_unique {b : ℕ → ℕ} (hb : ∀ i, 0 < b i) {k d e : ℕ}
    (hd : DigitAt b k d) (he : DigitAt b k e) : d = e := by
  obtain ⟨i, u, hu, rfl⟩ := hd
  obtain ⟨j, v, hv, rfl⟩ := he
  have hu' : startOf b i + u.val < startOf b (i + 1) := by
    rw [start_succ]
    exact Nat.add_lt_add_left u.isLt _
  have hv' : startOf b j + v.val < startOf b (j + 1) := by
    rw [start_succ]
    exact Nat.add_lt_add_left v.isLt _
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have hm : startOf b (i + 1) ≤ startOf b j :=
        (start_mono hb).monotone (Nat.succ_le_of_lt h)
      omega
    · exact h
    · have hm : startOf b (j + 1) ≤ startOf b i :=
        (start_mono hb).monotone (Nat.succ_le_of_lt h)
      omega
  subst j
  have huv : u = v := Fin.ext (by omega)
  subst v
  rfl

private theorem a_allowed : Allowed a := by
  refine ⟨a_inj, a_pos, ?_⟩
  intro i
  let k := target a i
  have existsEnd : ∃ j, k < (state (j + 1)).pos :=
    ⟨k, (Nat.lt_succ_self k).trans_le (pos_ge _)⟩
  let j := Nat.find existsEnd
  have hj : k < (state (j + 1)).pos := Nat.find_spec existsEnd
  have hstart : (state j).pos ≤ k := by
    by_contra! hk
    have hjpos : 0 < j := by
      by_contra! hn
      have hz : j = 0 := Nat.eq_zero_of_le_zero hn
      rw [hz] at hk
      exact (Nat.not_lt_zero k) hk
    have hlt : j - 1 < j := by omega
    have heq : j - 1 + 1 = j := by omega
    apply Nat.find_min existsEnd hlt
    rwa [heq]
  have hij : i < j := by
    by_contra! h
    have hm : (state (j + 1)).pos ≤ (state (i + 1)).pos :=
      pos_mono.monotone (Nat.succ_le_succ h)
    have hki : (state (i + 1)).pos ≤ k := by
      rw [state_pos]
      exact Nat.le_add_right _ _
    exact (not_lt_of_ge (hm.trans hki)) hj
  have hreq := (request_iff j k (a i % 2)).mpr ⟨hstart, i, hij, rfl, rfl⟩
  have hend : (state (j + 1)).pos = (state j).pos + width (a j) := by
    rw [state_succ]
    rfl
  let u : Fin (width (a j)) := ⟨k - (state j).pos, by omega⟩
  have hu : (state j).pos + u.val = k := by dsimp [u]; omega
  have hd := (a_good j).2.2.1 u (a i % 2) (by rwa [hu])
  refine ⟨(digits (a j)).get u, ⟨j, u, ?_, rfl⟩, hd⟩
  rw [← state_pos, hu]
  change target a i = _
  have hm := a_pos i
  unfold target
  omega

private theorem prefix_start {b : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = b i)
    {j : ℕ} (hj : j ≤ n) : startOf a j = startOf b j := by
  unfold startOf
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i ((Finset.mem_range.mp hi).trans_le hj)]

private theorem competing_good {b : ℕ → ℕ} (hb : Allowed b) {n : ℕ}
    (hpre : ∀ i < n, a i = b i) : Good (state n) (b n) := by
  have hpos : (state n).pos = startOf b n := (state_pos n).trans (prefix_start hpre le_rfl)
  have hold (j : ℕ) (hj : j < n) :
      ∃ d, DigitAt b (target a j) d ∧ d % 2 = a j % 2 := by
    obtain ⟨d, hd, hpar⟩ := hb.2.2 j
    have hbj := hb.2.1 j
    have ht : target a j = startOf b (j + 1) + b j - 1 := by
      have heq : startOf a (j + 1) = startOf b (j + 1) :=
        prefix_start hpre (Nat.succ_le_of_lt hj)
      rw [target, heq, hpre j hj]
      omega
    exact ⟨d, ht ▸ hd, by rwa [hpre j hj]⟩
  refine ⟨hb.2.1 n, ?_, ?_, ?_⟩
  · intro hm
    obtain ⟨j, hj, hjm⟩ := (used_iff n _).mp hm
    exact hj.ne (hb.1 ((hpre j hj).symm.trans hjm))
  · intro i r hi
    obtain ⟨_, j, hj, ht, hr⟩ := (request_iff n _ _).mp hi
    obtain ⟨d, hd, hpar⟩ := hold j hj
    have hlocal : DigitAt b (target a j) ((digits (b n)).get i) :=
      ⟨n, i, by rw [ht, hpos], rfl⟩
    rw [digitAt_unique hb.2.1 hlocal hd, hpar, hr]
  · intro r hi
    obtain ⟨_, j, hj, ht, hr⟩ := (request_iff n _ _).mp hi
    obtain ⟨d, hd, hdpar⟩ := hold j hj
    obtain ⟨e, he, hepar⟩ := hb.2.2 n
    have htarget : requestPos (state n) (b n) = startOf b (n + 1) + b n - 1 := by
      rw [requestPos, endPos, hpos, start_succ]
      have := hb.2.1 n
      omega
    rw [ht, htarget] at hd
    rw [← hepar, ← hr, ← hdpar, digitAt_unique hb.2.1 he hd]

private theorem a_earliest (b : ℕ → ℕ) (hb : Allowed b) : a = b ∨ Earlier a b := by
  classical
  by_cases h : a = b
  · exact Or.inl h
  · have hex : ∃ i, a i ≠ b i := by
      by_contra! hn
      exact h (funext hn)
    let j := Nat.find hex
    have hj : a j ≠ b j := Nat.find_spec hex
    have hpre : ∀ i < j, a i = b i := fun i hi => not_not.mp (Nat.find_min hex hi)
    exact Or.inr ⟨j, hpre, lt_of_le_of_ne (a_min (competing_good hb hpre)) hj⟩

private theorem state_card (n : ℕ) :
    (state n).used.card ≤ n ∧ (state n).requests.card ≤ n := by
  induction n with
  | zero => simp [state, initial]
  | succ n ih =>
    rw [state_succ]
    constructor
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih.1)
    · refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      exact (Finset.card_filter_le _ _).trans ih.2

private theorem a_width_le {n L : ℕ} (hL : 0 < L) (hn : 2 * n < 2 ^ L) :
    width (a n) ≤ L := by
  have h := state_card n
  obtain ⟨v, hv, hvL⟩ := good_with_width (state_coherent n) hL (by omega)
  rw [← hvL]
  simpa only [width, digits, List.length_reverse] using
    Nat.le_length_digits_le 10 (a n) v (a_min hv)

private def consumes (n : ℕ) : Prop := ∃ p ∈ (state n).requests, p.1 < (state (n + 1)).pos

/-- If a value stays unused, its digit block and request would both fit inside each
sufficiently late greedy block. Something in the greedy block must forbid that choice. -/
private theorem consumes_of_missing {m : ℕ} (hm : 0 < m) (hm' : ∀ i, a i ≠ m) :
    ∃ N, ∀ n ≥ N, consumes n := by
  let W := width m + m
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp a_inj.nat_tendsto_atTop (10 ^ W)
  refine ⟨N, fun n hn => ?_⟩
  have hW : W ≤ width (a n) := by
    by_contra! h
    have hp : (10 : ℕ) ^ width (a n) ≤ 10 ^ W :=
      Nat.pow_le_pow_right (by decide) h.le
    have hlt : a n < 10 ^ width (a n) := by
      simpa only [width, digits, List.length_reverse] using
        (Nat.lt_base_pow_length_digits (b := 10) (m := a n) (by decide))
    exact (not_lt_of_ge (hN n hn)) (hlt.trans_le hp)
  by_contra h
  have hclear (p : ℕ × ℕ) (hp : p ∈ (state n).requests) :
      (state (n + 1)).pos ≤ p.1 := by
    by_contra! hpos
    exact h ⟨p, hp, hpos⟩
  have hnext : (state (n + 1)).pos = (state n).pos + width (a n) := by
    rw [state_succ]
    rfl
  have hg : Good (state n) m := by
    refine ⟨hm, ?_, ?_, ?_⟩
    · intro hu
      obtain ⟨j, _, hj⟩ := (used_iff n _).mp hu
      exact hm' j hj
    · intro i r hi
      have hge := hclear _ hi
      have hil := i.isLt
      dsimp [W] at hW
      dsimp at hge
      omega
    · intro r hr
      have hge := hclear _ hr
      simp only [requestPos, endPos] at hge
      dsimp [W] at hW
      omega
  have hle : width (a n) ≤ width m := by
    simpa only [width, digits, List.length_reverse] using
      Nat.le_length_digits_le 10 (a n) m (a_min hg)
  dsimp [W] at hW
  omega

private theorem requests_nonincreasing {n : ℕ} (hc : consumes n) :
    (state (n + 1)).requests.card ≤ (state n).requests.card := by
  obtain ⟨p, hp, hpos⟩ := hc
  have hnext : (state (n + 1)).pos = endPos (state n) (a n) := by
    rw [state_succ]
    rfl
  let R := (state n).requests.filter (fun u => endPos (state n) (a n) ≤ u.1)
  have hlt : R.card < (state n).requests.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨p, hp, fun h => (not_le_of_gt (hnext ▸ hpos)) (Finset.mem_filter.mp h).2⟩
  rw [state_succ]
  change (insert (requestPos (state n) (a n), a n % 2) R).card ≤ _
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_of_lt hlt)

private noncomputable def before (k n : ℕ) : Finset (ℕ × ℕ) :=
  (state n).requests.filter (fun p => p.1 < k)

private theorem before_decreases {k n : ℕ} (hc : consumes n)
    (hk : (state (n + 1)).pos ≤ k)
    (ht : k ≤ target a n) : (before k (n + 1)).card < (before k n).card := by
  have hnew : k ≤ requestPos (state n) (a n) := by rwa [requestPos_a]
  have he : (state (n + 1)).pos = endPos (state n) (a n) := by
    rw [state_succ]
    rfl
  have hsub : before k (n + 1) ⊆ before k n := by
    intro p hp
    unfold before at hp ⊢
    rw [state_succ] at hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hpk⟩
    change p ∈ insert _ ((state n).requests.filter _) at hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact False.elim ((not_lt_of_ge hnew) hpk)
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hpk⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset hsub]
  obtain ⟨p, hp, hpos⟩ := hc
  refine ⟨p, Finset.mem_filter.mpr ⟨hp, hpos.trans_le hk⟩, ?_⟩
  intro hs
  have hs' := (Finset.mem_filter.mp hs).1
  rw [state_succ] at hs'
  change p ∈ insert _ ((state n).requests.filter _) at hs'
  rcases Finset.mem_insert.mp hs' with h | h
  · subst p
    exact (not_lt_of_ge (hk.trans hnew)) hpos
  · exact (not_le_of_gt (he ▸ hpos)) (Finset.mem_filter.mp h).2

private theorem pos_span {n L d : ℕ} (h : ∀ i < d, width (a (n + i)) ≤ L) :
    (state (n + d)).pos ≤ (state n).pos + d * L := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hb := ih (fun i hi => h i (hi.trans (Nat.lt_succ_self _)))
    have hw := h d (Nat.lt_succ_self _)
    change (state (n + d + 1)).pos ≤ _
    rw [state_succ]
    change (state (n + d)).pos + width (a (n + d)) ≤ _
    rw [Nat.succ_mul]
    omega

/-- If every block in a window consumes a request, at least one term has value no
larger than the upper bound on the total width. Otherwise all new requests lie past
the window, and the requests already present cannot supply every block. -/
private theorem a_window {n H L : ℕ} (hcard : (state n).requests.card < H)
    (hc : ∀ i < H, consumes (n + i)) (hw : ∀ i < H, width (a (n + i)) ≤ L) :
    ∃ i < H, a (n + i) ≤ H * L := by
  by_contra! hbig
  let k := (state (n + H)).pos
  have hk : k ≤ (state n).pos + H * L := pos_span hw
  have hcount : ∀ i ≤ H, (before k (n + i)).card + i ≤ (before k n).card := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i < H := Nat.lt_of_succ_le hi
      have hprev := ih hi'.le
      have hupper : (state (n + i + 1)).pos ≤ k :=
        pos_mono.monotone (show n + i + 1 ≤ n + H by omega)
      have htarget : k ≤ target a (n + i) := by
        have hbase : (state n).pos ≤ (state (n + i + 1)).pos :=
          pos_mono.monotone (by omega)
        have ha := hbig i hi'
        simp only [target, ← state_pos]
        omega
      have hdrop := before_decreases (hc i hi') hupper htarget
      change (before k (n + i + 1)).card + (i + 1) ≤ _
      omega
  have hend := hcount H le_rfl
  have hfilter : (before k n).card ≤ (state n).requests.card := Finset.card_filter_le _ _
  omega

private theorem square_le_two_pow {L : ℕ} (hL : 4 ≤ L) : L * L ≤ 2 ^ L := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hL
  clear hL
  induction j with
  | zero => decide
  | succ j ih =>
    have hs : (4 + j + 1) * (4 + j + 1) ≤ 2 * ((4 + j) * (4 + j)) := by
      nlinarith
    rw [show 4 + j.succ = (4 + j) + 1 by omega, pow_succ]
    exact hs.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 ih)

private theorem a_surj (m : ℕ) (hm : 0 < m) : ∃ n, a n = m := by
  classical
  by_contra! hmissing
  obtain ⟨N, hN⟩ := consumes_of_missing hm hmissing
  let H := (state N).requests.card + 1
  have hH : 0 < H := Nat.succ_pos _
  have hbound (n : ℕ) (hn : N ≤ n) : (state n).requests.card < H := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction j with
    | zero => simp [H]
    | succ j ih =>
      have hh := requests_nonincreasing (hN (N + j) (Nat.le_add_right _ _))
      exact hh.trans_lt ih
  let L := 2 * N + 4 * H + 2 * H * H + 5
  let T := H * L + 2
  let M := N + T * H
  have hL : 4 ≤ L := by dsimp [L]; omega
  have hpow : 2 * M < 2 ^ L := by
    suffices h : 2 * M < L * L by exact h.trans_le (square_le_two_pow hL)
    have hcoeff : 2 * H * H + 1 ≤ L := by dsimp [L]; omega
    have hmul := Nat.mul_le_mul_right L hcoeff
    have hconst : 2 * N + 4 * H < L := by dsimp [L]; omega
    dsimp only [M, T]
    nlinarith only [hmul, hconst]
  have hshort (n : ℕ) (hn : n < M) : width (a n) ≤ L :=
    a_width_le (by omega) (by omega)
  have hblock (j : Fin T) :
      ∃ i : ℕ, N + j.val * H ≤ i ∧ i < N + (j.val + 1) * H ∧ a i < H * L + 1 := by
    let n := N + j.val * H
    have hlast : n + H ≤ M := by
      have hmul : (j.val + 1) * H ≤ T * H :=
        Nat.mul_le_mul_right H j.isLt
      simpa only [n, M, Nat.add_mul, Nat.one_mul, Nat.add_assoc] using
        Nat.add_le_add_left hmul N
    obtain ⟨i, hi, hm⟩ := a_window (n := n) (H := H) (L := L)
      (hbound n (Nat.le_add_right _ _))
      (fun i _ => hN _ ((Nat.le_add_right N (j.val * H)).trans (Nat.le_add_right n i)))
      (fun _ hi => hshort _ (by omega))
    refine ⟨n + i, Nat.le_add_right _ _, ?_, by omega⟩
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    change n + i < n + H
    omega
  choose ix hlow hhigh hval using hblock
  let f : Fin T → Fin (H * L + 1) := fun j => ⟨a (ix j), hval j⟩
  have hf : Function.Injective f := by
    intro j k h
    have hix : ix j = ix k := a_inj (congrArg Fin.val h)
    apply Fin.ext
    rcases lt_trichotomy j.val k.val with hjk | hjk | hjk
    · have hmul : (j.val + 1) * H ≤ k.val * H :=
        Nat.mul_le_mul_right H hjk
      have := hhigh j
      have := hlow k
      omega
    · exact hjk
    · have hmul : (k.val + 1) * H ≤ j.val * H :=
        Nat.mul_le_mul_right H hjk
      have := hhigh k
      have := hlow j
      omega
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  dsimp [T] at hcard
  omega

end OMA.P_oeis_a322466

open OMA.P_oeis_a322466 in
theorem OMA.solution : type_of% @OMA.S_oeis_a322466.main := by
  exact ⟨a, a_allowed, a_earliest, a_surj⟩
