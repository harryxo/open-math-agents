import OMAStatements.S_oeis_a227761
import Mathlib

namespace OMA.P_oeis_a227761

open OMA.S_oeis_a227761

private def sparse (k b j x r : ℕ) : Encoding :=
  ⟨k, b, fun t => (if t = j then x else 0) + (if t = 1 then r else 0)⟩

private theorem in_indices (c : Encoding) (j : ℕ) :
    j ∈ indices c ↔ 1 ≤ j ∧ j < c.parts :=
  Finset.mem_Ico

private theorem sparse_deficit {k b j x r : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    deficit (sparse k b j x r) = j * x + r := by
  have hk : 1 < k := by omega
  simp [deficit, indices, sparse, mul_add, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_Ico, hj, hjk, hk]

private theorem sparse_gapSum {k b j x r : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    gapSum (sparse k b j x r) = x + r := by
  have hk : 1 < k := by omega
  simp [gapSum, indices, sparse, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_Ico, hj, hjk, hk]

private theorem sparse_rep {n k b j x r : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    (hb : x + r < b) (hn : n + (j * x + r) = k * b) :
    Represents n (sparse k b j x r) := by
  unfold Represents
  rw [sparse_gapSum hj hjk, sparse_deficit hj hjk]
  exact ⟨by change 0 < k; omega, hb, hn⟩

private def flat (k b : ℕ) : Encoding := ⟨k, b, fun _ => 0⟩

private theorem flat_rep {n k b : ℕ} (hk : 0 < k) (hb : 0 < b) (hn : n = k * b) :
    Represents n (flat k b) := by
  simpa [Represents, gapSum, deficit, flat] using And.intro hk (And.intro hb hn)

private theorem weight_le (c : Encoding) {j : ℕ} (hj : j ∈ indices c) :
    j * c.gap j ≤ deficit c :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (i * c.gap i)) hj

private theorem two_weights_le (c : Encoding) {i j : ℕ}
    (hi : i ∈ indices c) (hj : j ∈ indices c) (hij : i ≠ j) :
    i * c.gap i + j * c.gap j ≤ deficit c := by
  have hi' : i ∈ (indices c).erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
  have h := Finset.single_le_sum (fun t _ => Nat.zero_le (t * c.gap t)) hi'
  have he := Finset.sum_erase_add (s := indices c) (f := fun t => t * c.gap t) hj
  unfold deficit
  omega

private theorem gap_zero (c : Encoding) {j : ℕ} (hj : j ∈ indices c)
    (hD : deficit c < j) : c.gap j = 0 := by
  by_contra h
  have hmul := Nat.mul_le_mul_left j (show 1 ≤ c.gap j by omega)
  rw [Nat.mul_one] at hmul
  have := weight_le c hj
  omega

private theorem gap_le_deficit (c : Encoding) {j : ℕ} (hj : j ∈ indices c) :
    c.gap j ≤ deficit c := by
  have h := Nat.mul_le_mul_right (c.gap j) ((in_indices c j).mp hj).1
  rw [Nat.one_mul] at h
  exact h.trans (weight_le c hj)

private def CleanBefore (c : Encoding) (i : ℕ) : Prop :=
  ∀ t : ℕ, 0 < t → t < i → repeatAt c t = 0

private theorem clean_mono {c : Encoding} {i j : ℕ} (h : CleanBefore c j) (hij : i ≤ j) :
    CleanBefore c i :=
  fun t ht hti => h t ht (hti.trans_le hij)

private theorem clean_of_bound (c : Encoding) {i : ℕ} (hi : i ≤ c.parts)
    (hD : deficit c ≤ c.parts - i) : CleanBefore c i := by
  intro t ht hti
  rw [repeatAt, if_neg (by omega)]
  exact gap_zero c ((in_indices c _).mpr ⟨by omega, by omega⟩) (by omega)

private theorem clean_sparse {k b j x r : ℕ} (hj : 1 ≤ j) :
    CleanBefore (sparse k b j x r) (k - j) := by
  intro t ht hti
  have htk : t ≠ k := by omega
  have htj : k - t ≠ j := by omega
  have ht1 : k - t ≠ 1 := by omega
  simp [repeatAt, sparse, htk, htj, ht1]

private theorem repeat_sparse {k b j x r : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    repeatAt (sparse k b j x r) (k - j) = x + (if j = 1 then r else 0) := by
  have hki : k - j ≠ k := by omega
  have hkj : k - (k - j) = j := by omega
  simp [repeatAt, sparse, hki, hkj]

private theorem prefer_even {c d : Encoding} {i : ℕ}
    (hw : c.parts + c.largest = d.parts + d.largest)
    (hi : 0 < i) (hic : i ≤ c.parts) (hid : i ≤ d.parts)
    (hc : CleanBefore c i) (hd : CleanBefore d i) (hpar : Even i)
    (hrep : repeatAt d i < repeatAt c i) : Earlier c d :=
  Or.inr ⟨hw, i, hi, hic, hid, fun t ht hti => (hc t ht hti).trans (hd t ht hti).symm,
    Or.inl ⟨hpar, hrep⟩⟩

private theorem prefer_odd {c d : Encoding} {i : ℕ}
    (hw : c.parts + c.largest = d.parts + d.largest)
    (hi : 0 < i) (hic : i ≤ c.parts) (hid : i ≤ d.parts)
    (hc : CleanBefore c i) (hd : CleanBefore d i) (hpar : Odd i)
    (hrep : repeatAt c i < repeatAt d i) : Earlier c d :=
  Or.inr ⟨hw, i, hi, hic, hid, fun t ht hti => (hc t ht hti).trans (hd t ht hti).symm,
    Or.inr ⟨hpar, hrep⟩⟩

private theorem rectangle_fit {n a b : ℕ} (hn : 0 < n) (hab : n ≤ a * b) :
    ∃ d : Encoding, Represents n d ∧ d.parts ≤ a ∧ d.largest ≤ b := by
  have ha : 0 < a := by
    by_contra h
    have : a = 0 := by omega
    simp [this] at hab
    omega
  have hb : 0 < b := by
    by_contra h
    have : b = 0 := by omega
    simp [this] at hab
    omega
  by_cases hbn : n ≤ b
  · exact ⟨flat 1 n, flat_rep (by decide) hn (by simp), ha, hbn⟩
  let q := (n - 1) / b
  have hmod := Nat.mod_lt (n - 1) hb
  have hdiv : b * q + (n - 1) % b = n - 1 := Nat.div_add_mod (n - 1) b
  have hlow : q * b < n := by rw [Nat.mul_comm]; omega
  have hhigh : n ≤ (q + 1) * b := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q]; omega
  have hq : 0 < q := by
    by_contra h
    have : q = 0 := Nat.eq_zero_of_not_pos h
    simp [this] at hhigh
    omega
  have hqa : q + 1 ≤ a := by
    by_contra h
    have := Nat.mul_le_mul_right b (show a ≤ q by omega)
    omega
  let d := (q + 1) * b - n
  have hd : d < b := by
    dsimp [d]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨sparse (q + 1) b 1 d 0, ?_, hqa, le_rfl⟩
  apply sparse_rep (by decide) (by omega)
  · omega
  · rw [Nat.one_mul, Nat.add_zero]
    exact Nat.add_sub_of_le hhigh

private theorem rectangle_lower {n : ℕ} {c : Encoding} (hn : 0 < n) (hc : Optimal n c)
    {a b : ℕ} (hab : n ≤ a * b) : c.parts + c.largest ≤ a + b := by
  obtain ⟨d, hd, hda, hdb⟩ := rectangle_fit hn hab
  by_contra h
  exact hc.2 d hd (Or.inl (by omega))

/-- At minimum width the deficit is smaller than either dimension of the rectangle. -/
private theorem rectangle_slack {n a b : ℕ} {c : Encoding} (hn : 0 < n) (hc : Optimal n c)
    (hw : a + b = c.parts + c.largest) (hab : n ≤ a * b) :
    a * b - n < a ∧ a * b - n < b := by
  have ha : 0 < a := by
    by_contra h
    have : a = 0 := by omega
    simp [this] at hab
    omega
  have hb : 0 < b := by
    by_contra h
    have : b = 0 := by omega
    simp [this] at hab
    omega
  have hmul₁ : a * (b - 1) + a = a * b := by
    calc
      _ = a * (b - 1 + 1) := by ring
      _ = a * b := by congr 1; omega
  have hmul₂ : (a - 1) * b + b = a * b := by
    calc
      _ = (a - 1 + 1) * b := by ring
      _ = a * b := by congr 1; omega
  constructor
  · by_contra h
    have hle : n ≤ a * (b - 1) := by omega
    have := rectangle_lower hn hc hle
    omega
  · by_contra h
    have hle : n ≤ (a - 1) * b := by omega
    have := rectangle_lower hn hc hle
    omega

/-- The largest affordable gap index that lengthens a zero-run. -/
private def preferredGap (k D : ℕ) : ℕ :=
  if D % 2 = k % 2 then D else D - 1

private theorem preferred_properties {k D : ℕ} (hD : 2 ≤ D) (hk : D < k) :
    let j := preferredGap k D
    1 ≤ j ∧ j < k ∧ j ≤ D ∧ D ≤ j + 1 ∧ Even (k - j) := by
  dsimp [preferredGap]
  split <;> rw [Nat.even_iff] <;> omega

private theorem preferred_odd_above {k D : ℕ} (hD : 2 ≤ D) (hk : D < k)
    (h : preferredGap k D < D) : Odd (k - D) := by
  unfold preferredGap at h
  rw [Nat.odd_iff]
  split at h <;> omega

private theorem same_width_spike {n a b : ℕ} {c : Encoding}
    (hn : 0 < n) (hc : Optimal n c)
    (hw : a + b = c.parts + c.largest)
    (hab : n ≤ a * b) (hD : 2 ≤ a * b - n) :
    let j := preferredGap a (a * b - n)
    let d := sparse a b j 1 (a * b - n - j)
    Represents n d ∧ 1 ≤ j ∧ j < a ∧ Even (a - j) ∧
      CleanBefore d (a - j) ∧ 0 < repeatAt d (a - j) := by
  dsimp only
  obtain ⟨hDa, hDb⟩ := rectangle_slack hn hc hw hab
  obtain ⟨hj, hja, hjD, hDj, he⟩ := preferred_properties hD hDa
  refine ⟨sparse_rep hj hja (by omega) ?_, hj, hja, he, clean_sparse hj, ?_⟩
  · rw [Nat.mul_one, Nat.add_sub_of_le hjD, Nat.add_sub_of_le hab]
  · rw [repeat_sparse hj hja]
    omega

private theorem spike_beats_later {n a b i : ℕ} {c : Encoding}
    (hn : 0 < n) (hc : Optimal n c)
    (hw : a + b = c.parts + c.largest)
    (hab : n ≤ a * b) (hD : 2 ≤ a * b - n)
    (hi : i ≤ c.parts) (hclean : CleanBefore c i)
    (hbetter : a - preferredGap a (a * b - n) < i) : False := by
  obtain ⟨hd, hj, hja, he, hdc, hdp⟩ := same_width_spike hn hc hw hab hD
  apply hc.2 _ hd
  refine prefer_even hw (by omega) (by change _ ≤ a; omega) (by omega)
    hdc (clean_mono hclean hbetter.le) he ?_
  rw [hclean _ (by omega) hbetter]
  exact hdp

/-- Leaving the first affordable zero-run short would allow an earlier code. -/
private theorem optimal_preferred {n : ℕ} {c : Encoding}
    (hn : 0 < n) (hc : Optimal n c) (hD : 2 ≤ deficit c) :
    0 < c.gap (preferredGap c.parts (deficit c)) := by
  have hprod := hc.1.2.2
  have hle : n ≤ c.parts * c.largest := by omega
  have hdiff : c.parts * c.largest - n = deficit c := by omega
  have hDk : deficit c < c.parts :=
    hdiff ▸ (rectangle_slack hn hc rfl hle).1
  let j := preferredGap c.parts (deficit c)
  let d := sparse c.parts c.largest j 1 (deficit c - j)
  obtain ⟨hj, hjk, hjD, hDj, he⟩ := preferred_properties hD hDk
  have hd : Represents n d := by
    have hb := (rectangle_slack hn hc rfl hle).2
    rw [hdiff] at hb
    apply sparse_rep hj hjk (by omega)
    rw [Nat.mul_one, Nat.add_sub_of_le hjD]
    exact hprod
  have hdclean : CleanBefore d (c.parts - j) := clean_sparse hj
  have hdrepeat : 0 < repeatAt d (c.parts - j) := by
    rw [repeat_sparse hj hjk]
    omega
  have htop : j < deficit c → c.gap (deficit c) = 0 := by
    intro hlt
    by_contra hpos
    let i := c.parts - deficit c
    have hi : 0 < i := by omega
    have hik : i < c.parts := by omega
    have hij : i < c.parts - j := by omega
    have hcRepeat : 0 < repeatAt c i := by
      rw [repeatAt, if_neg hik.ne, show c.parts - i = deficit c by omega]
      omega
    apply hc.2 d hd
    refine prefer_odd rfl hi (by change i ≤ c.parts; omega) hik.le
      (clean_mono hdclean hij.le) (clean_of_bound c hik.le (by omega))
      (preferred_odd_above hD hDk hlt) ?_
    rw [hdclean i hi hij]
    exact hcRepeat
  have hclean : CleanBefore c (c.parts - j) := by
    intro t ht hti
    rw [repeatAt, if_neg (by omega)]
    have hgt : j < c.parts - t := by omega
    by_cases htD : c.parts - t = deficit c
    · rw [htD]
      exact htop (by omega)
    · exact gap_zero c ((in_indices c _).mpr ⟨by omega, by omega⟩) (by omega)
  by_contra hzero
  have hzero' : c.gap j = 0 := Nat.eq_zero_of_not_pos hzero
  apply hc.2 d hd
  refine prefer_even rfl (by omega) (by change _ ≤ c.parts; omega) (by omega)
    hdclean hclean he ?_
  rw [repeatAt, if_neg (by omega), show c.parts - (c.parts - j) = j by omega, hzero']
  exact hdrepeat

private theorem gap_two_from_small_deficit {n : ℕ} {c : Encoding}
    (hn : 0 < n) (hc : Optimal n c) (hD : deficit c = 2) (hk : Odd c.parts) :
    GapTwo c := by
  have hprod := hc.1.2.2
  have hle : n ≤ c.parts * c.largest := by omega
  have hslack := (rectangle_slack hn hc rfl hle).1
  have hk3 : 2 < c.parts := by omega
  have hj : 1 ∈ indices c := (in_indices c _).mpr ⟨le_rfl, by omega⟩
  have hj' : preferredGap c.parts (deficit c) = 1 := by
    rw [Nat.odd_iff] at hk
    simp [preferredGap, hD, hk]
  have hpos := optimal_preferred hn hc (show 2 ≤ deficit c by omega)
  rw [hj'] at hpos
  have hrest : ∀ j ∈ indices c, j ≠ 1 → c.gap j = 0 := by
    intro j hjm hjn
    by_contra hz
    have hj2 : 2 ≤ j := by have := (in_indices c j).mp hjm; omega
    have hmul := Nat.mul_le_mul_left j (show 1 ≤ c.gap j by omega)
    rw [Nat.mul_one] at hmul
    have hw := two_weights_le c hjm hj hjn
    rw [Nat.one_mul] at hw
    omega
  have hsum : deficit c = c.gap 1 := by
    unfold deficit
    rw [Finset.sum_eq_single_of_mem 1 hj]
    · simp
    · intro j hjm hjn
      rw [hrest j hjm hjn, Nat.mul_zero]
  exact ⟨⟨1, hj, by omega⟩, fun j hjm => (gap_le_deficit c hjm).trans hD.le⟩

private theorem gap_two_forces_small_deficit {n : ℕ} {c : Encoding}
    (hn : 0 < n) (hc : Optimal n c) (hg : GapTwo c) :
    deficit c = 2 ∧ Odd c.parts ∧ c.gap 1 = 2 ∧ CleanBefore c (c.parts - 1) := by
  obtain ⟨t, ht, ht2⟩ := hg.1
  have hti := (in_indices c t).mp ht
  have hwt := weight_le c ht
  rw [ht2] at hwt
  have hD : 2 ≤ deficit c := by omega
  have hprod := hc.1.2.2
  have hle : n ≤ c.parts * c.largest := by omega
  have hslack := (rectangle_slack hn hc rfl hle).1
  have hDk : deficit c < c.parts := by omega
  let j := preferredGap c.parts (deficit c)
  obtain ⟨hj, hjk, _, hDj, hjEven⟩ := preferred_properties hD hDk
  have hpos : 0 < c.gap j := optimal_preferred hn hc hD
  have hj1 : j = 1 := by
    by_contra h
    have hj2 : 2 ≤ j := by omega
    by_cases htj : t = j
    · subst t
      omega
    · have hsum := two_weights_le c ht ((in_indices c j).mpr ⟨hj, hjk⟩) htj
      have hmul := Nat.mul_le_mul_left j (show 1 ≤ c.gap j by omega)
      rw [Nat.mul_one] at hmul
      rw [ht2] at hsum
      omega
  have hd2 : deficit c = 2 := by omega
  have ht1 : t = 1 := by omega
  subst t
  have hodd : Odd c.parts := by
    rw [Nat.even_iff] at hjEven
    rw [Nat.odd_iff]
    omega
  have hclean : CleanBefore c (c.parts - 1) := by
    intro i hi hix
    rw [repeatAt, if_neg (by omega)]
    let u := c.parts - i
    have hu : u ∈ indices c := (in_indices c _).mpr ⟨by omega, by omega⟩
    have hu1 : u ≠ 1 := by omega
    have hsum := two_weights_le c hu ht hu1
    rw [ht2, Nat.one_mul] at hsum
    have hu0 : c.gap u = 0 := by
      by_contra hz
      have hmul := Nat.mul_le_mul_left u (show 1 ≤ c.gap u by omega)
      rw [Nat.mul_one] at hmul
      omega
    exact hu0
  exact ⟨hd2, hodd, ht2, hclean⟩

/-- A gap of two can survive only in the two indicated rectangular configurations. -/
private theorem gapTwo_positions {n : ℕ} {c : Encoding}
    (hn : 0 < n) (hc : Optimal n c) (hg : GapTwo c) :
    ∃ r : ℕ, 3 ≤ r ∧ n + (if Even r then 3 else 2) = r ^ 2 := by
  obtain ⟨hD, hodd, hg1, hclean⟩ := gap_two_forces_small_deficit hn hc hg
  have hprod : n + 2 = c.parts * c.largest := by
    simpa [hD] using hc.1.2.2
  have hle : n ≤ c.parts * c.largest := by omega
  obtain ⟨hslack₁, hslack₂⟩ := rectangle_slack hn hc rfl hle
  have hk3 : 3 ≤ c.parts := by omega
  have hb3 : 3 ≤ c.largest := by omega
  have hk_le_b : c.parts ≤ c.largest := by
    by_contra h
    have hswap : c.largest * c.parts = n + 2 := by
      rw [Nat.mul_comm, ← hprod]
    have hpref : 1 ≤ preferredGap c.largest (c.largest * c.parts - n) :=
      (preferred_properties (by omega) (by omega)).1
    exact spike_beats_later (a := c.largest) (b := c.parts) hn hc
      (by omega) (by omega) (by omega) (by omega) hclean (by omega)
  have hb_le : c.largest ≤ c.parts + 2 := by
    by_contra h
    let a := c.parts + 1
    let b := c.largest - 1
    have habw : a + b = c.parts + c.largest := by dsimp [a, b]; omega
    have hab : a * b + a = c.parts * c.largest + c.largest := by
      calc
        _ = a * (b + 1) := by ring
        _ = _ := by
          rw [show b + 1 = c.largest by dsimp [b]; omega]
          simp [a, Nat.add_mul]
    have ha : a = c.parts + 1 := rfl
    have hmargin : n + 4 ≤ a * b := by omega
    have habn : n ≤ a * b := by omega
    have hd4 : 4 ≤ a * b - n := by omega
    have hpar : a % 2 = 0 := by
      rw [Nat.odd_iff] at hodd
      dsimp [a]
      omega
    have hpg : 4 ≤ preferredGap a (a * b - n) := by
      unfold preferredGap
      split <;> omega
    exact spike_beats_later hn hc habw habn (by omega)
      (show c.parts - 1 ≤ c.parts by omega) hclean (by dsimp [a] at hpg ⊢; omega)
  have hno_next : c.largest ≠ c.parts + 1 := by
    intro hb
    let d := flat (c.parts - 1) (c.largest + 1)
    have hdprod : (c.parts - 1) * (c.largest + 1) = n := by
      have hm : (c.parts - 1) * (c.largest + 1) + (c.largest + 1) =
          c.parts * (c.largest + 1) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, show c.parts - 1 + 1 = c.parts by omega]
      rw [Nat.mul_succ c.parts c.largest] at hm
      omega
    have hd : Represents n d := flat_rep (by omega) (by omega) hdprod.symm
    have hpar : Even (c.parts - 1) := by
      rw [Nat.odd_iff] at hodd
      rw [Nat.even_iff]
      omega
    have hdclean : CleanBefore d (c.parts - 1) := by
      intro t _ ht
      simp [d, flat, repeatAt, if_neg (show t ≠ c.parts - 1 by omega)]
    have hds : repeatAt d (c.parts - 1) = c.largest := by
      simp [d, flat, repeatAt, gapSum]
    have hcs : repeatAt c (c.parts - 1) = 2 := by
      rw [repeatAt, if_neg (by omega), show c.parts - (c.parts - 1) = 1 by omega, hg1]
    apply hc.2 d hd
    refine prefer_even (by dsimp [d, flat]; omega) (by omega) (by rfl)
      (by omega) hdclean hclean hpar ?_
    omega
  by_cases hsame : c.largest = c.parts
  · refine ⟨c.parts, hk3, ?_⟩
    have hnot : ¬ Even c.parts := by
      rw [Nat.odd_iff] at hodd
      rw [Nat.even_iff]
      omega
    simpa [hnot, hsame, pow_two] using hprod
  · have hb : c.largest = c.parts + 2 := by omega
    have he : Even (c.parts + 1) := by
      rw [Nat.odd_iff] at hodd
      rw [Nat.even_iff]
      omega
    refine ⟨c.parts + 1, by omega, ?_⟩
    rw [if_pos he]
    rw [hb] at hprod
    nlinarith

/-- Near a square, the optimum has its balanced width and is off balance by at most one part. -/
private theorem square_width_bounds {n r : ℕ} {c : Encoding}
    (hn : 0 < n) (hc : Optimal n c) (hr : 3 ≤ r)
    (hnhi : n ≤ r ^ 2) (hnlo : r ^ 2 ≤ n + r - 1) (hnear : r ^ 2 ≤ n + 3) :
    c.parts + c.largest = 2 * r ∧ r - 1 ≤ c.parts ∧ c.parts ≤ r + 1 := by
  have hprod := hc.1.2.2
  have hle := rectangle_lower hn hc (show n ≤ r * r by simpa [pow_two] using hnhi)
  have hwidth : c.parts + c.largest = 2 * r := by
    by_contra h
    have hsmall : c.parts + c.largest + 1 ≤ 2 * r := by omega
    have hp : n ≤ c.parts * c.largest := by omega
    have hlow : r ^ 2 + 1 ≤ n + r := by omega
    clear hnlo hle
    zify at hsmall hp hlow
    have h₁ : 0 ≤ (2 * (r : ℤ) - 1 - (c.parts + c.largest)) := by omega
    have h₂ : 0 ≤ (2 * (r : ℤ) - 1 + (c.parts + c.largest)) := by omega
    nlinarith [mul_nonneg h₁ h₂, sq_nonneg ((c.parts : ℤ) - c.largest)]
  have hp : n ≤ c.parts * c.largest := by omega
  have hs : c.parts + c.largest = 2 * r := hwidth
  zify at hp hs hnear
  have heq : (c.parts : ℤ) * c.largest + ((c.parts : ℤ) - r) ^ 2 = (r : ℤ) ^ 2 := by
    have hl : (c.largest : ℤ) = 2 * (r : ℤ) - c.parts := by omega
    rw [hl]
    ring
  refine ⟨hwidth, ?_, ?_⟩
  · by_contra h
    have h₁ : (0 : ℤ) ≤ r - (c.parts : ℤ) - 2 := by omega
    have h₂ : (0 : ℤ) ≤ r - (c.parts : ℤ) + 2 := by omega
    nlinarith [mul_nonneg h₁ h₂]
  · by_contra h
    have h₁ : (0 : ℤ) ≤ (c.parts : ℤ) - r - 2 := by omega
    have h₂ : (0 : ℤ) ≤ (c.parts : ℤ) - r + 2 := by omega
    nlinarith [mul_nonneg h₁ h₂]

private theorem earlier_opposite {c d : Encoding} {i j : ℕ}
    (hw : c.parts + c.largest = d.parts + d.largest)
    (hi : 0 < i) (hic : i ≤ c.parts) (hj : 0 < j) (hjd : j ≤ d.parts)
    (hc : CleanBefore c i) (hd : CleanBefore d j) (he : Even i) (ho : Odd j)
    (hci : 0 < repeatAt c i) (hdj : 0 < repeatAt d j) : Earlier c d := by
  by_cases h : i < j
  · apply prefer_even hw hi hic (by omega) hc (clean_mono hd h.le) he
    rwa [hd i hi h]
  · have hji : j < i := by
      rw [Nat.even_iff] at he
      rw [Nat.odd_iff] at ho
      omega
    apply prefer_odd hw hj (by omega) hjd (clean_mono hc hji.le) hd ho
    rwa [hc j hj hji]

private theorem deficit_one {c : Encoding} (hk : 1 < c.parts) (hD : deficit c = 1) :
    c.gap 1 = 1 := by
  have hm : 1 ∈ indices c := (in_indices c _).mpr ⟨le_rfl, hk⟩
  have hs : deficit c = c.gap 1 := by
    unfold deficit
    rw [Finset.sum_eq_single_of_mem 1 hm]
    · simp
    · intro j hj hne
      rw [gap_zero c hj (by have := (in_indices c j).mp hj; omega), Nat.mul_zero]
  omega

/-- At each indicated index, compare the three possible pairs of dimensions. -/
private theorem positions_gapTwo {n : ℕ} {c : Encoding}
    (hn : 0 < n) (hc : Optimal n c) {r : ℕ} (hr : 3 ≤ r)
    (hval : n + (if Even r then 3 else 2) = r ^ 2) : GapTwo c := by
  have hr4 : Even r → 4 ≤ r := by
    intro he
    rw [Nat.even_iff] at he
    omega
  have hcap : n ≤ r ^ 2 := by split at hval <;> omega
  have hfloor : r ^ 2 ≤ n + r - 1 := by
    split at hval
    · rename_i he
      have := hr4 he
      omega
    · omega
  have hnear : r ^ 2 ≤ n + 3 := by split at hval <;> omega
  obtain ⟨hw, hlo, hhi⟩ := square_width_bounds hn hc hr hcap hfloor hnear
  have hprod := hc.1.2.2
  by_cases he : Even r
  · have hr4 := hr4 he
    rw [if_pos he] at hval
    let k := r - 1
    let d := sparse k (r + 1) 1 2 0
    have hwidth : d.parts + d.largest = c.parts + c.largest := by
      dsimp [d, sparse, k]
      omega
    have hrk : k + 1 = r := by dsimp [k]; omega
    have hrect : k * (r + 1) = n + 2 := by
      have hz : k * (r + 1) + (r + 1) = r * (r + 1) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, hrk]
      nlinarith
    have hd : Represents n d := by
      apply sparse_rep (by decide) (by dsimp [k]; omega) (by omega)
      simp [hrect]
    have hclean : CleanBefore d (r - 2) := by
      have h := clean_sparse (k := k) (b := r + 1) (x := 2) (r := 0) (show 1 ≤ 1 by decide)
      rwa [show k - 1 = r - 2 by dsimp [k]; omega] at h
    have hrepeat : repeatAt d (r - 2) = 2 := by
      rw [← show k - 1 = r - 2 by dsimp [k]; omega]
      simpa [d] using (repeat_sparse (k := k) (b := r + 1) (x := 2) (r := 0)
        (show 1 ≤ 1 by decide) (show 1 < k by dsimp [k]; omega))
    have heven : Even (r - 2) := by
      rw [Nat.even_iff] at he ⊢
      omega
    by_cases hl : c.parts = r - 1
    · have hb : c.largest = r + 1 := by omega
      have hD : deficit c = 2 := by
        rw [hl, hb, show (r - 1) * (r + 1) = n + 2 from hrect] at hprod
        omega
      have ho : Odd c.parts := by
        rw [Nat.odd_iff, hl]
        rw [Nat.even_iff] at he
        omega
      exact gap_two_from_small_deficit hn hc hD ho
    by_cases hm : c.parts = r
    · have hb : c.largest = r := by omega
      have hD : deficit c = 3 := by rw [hm, hb, ← pow_two] at hprod; omega
      by_cases hz : c.gap 3 = 0
      · have hcleanc : CleanBefore c (r - 2) := by
          intro t ht ht'
          rw [repeatAt, if_neg (by omega)]
          by_cases heq : c.parts - t = 3
          · rwa [heq]
          · exact gap_zero c ((in_indices c _).mpr ⟨by omega, by omega⟩) (by omega)
        have h2m : 2 ∈ indices c := (in_indices c _).mpr ⟨by decide, by omega⟩
        have h2 := weight_le c h2m
        have hrc : repeatAt c (r - 2) ≤ 1 := by
          rw [repeatAt, if_neg (by omega), show c.parts - (r - 2) = 2 by omega]
          omega
        exfalso
        apply hc.2 d hd
        exact prefer_even hwidth (by omega) (by change r - 2 ≤ k; dsimp [k]; omega)
          (by omega) hclean hcleanc heven (by omega)
      · have ho : Odd (r - 3) := by
          rw [Nat.even_iff] at he
          rw [Nat.odd_iff]
          omega
        have hcleanc : CleanBefore c (r - 3) := clean_of_bound c (by omega) (by omega)
        have hrc : 0 < repeatAt c (r - 3) := by
          rw [repeatAt, if_neg (by omega), show c.parts - (r - 3) = 3 by omega]
          omega
        exfalso
        apply hc.2 d hd
        exact earlier_opposite hwidth (by omega) (by change r - 2 ≤ k; dsimp [k]; omega)
          (by omega) (by omega) hclean hcleanc heven ho (by omega) hrc
    · have hu : c.parts = r + 1 := by omega
      have hb : c.largest = k := by dsimp [k]; omega
      have hD : deficit c = 2 := by rw [hu, hb, Nat.mul_comm, hrect] at hprod; omega
      have hcleanC : CleanBefore c (r - 2) := clean_of_bound c (by omega) (by omega)
      have hrepC : repeatAt c (r - 2) = 0 := by
        rw [repeatAt, if_neg (by omega), show c.parts - (r - 2) = 3 by omega]
        exact gap_zero c ((in_indices c _).mpr ⟨by decide, by omega⟩) (by omega)
      exfalso
      apply hc.2 d hd
      exact prefer_even hwidth (by omega) (by change r - 2 ≤ k; dsimp [k]; omega)
        (by omega) hclean hcleanC heven (by omega)
  · rw [if_neg he] at hval
    have ho : Odd r := by
      rw [Nat.even_iff] at he
      rw [Nat.odd_iff]
      omega
    by_cases hm : c.parts = r
    · have hb : c.largest = r := by omega
      have hD : deficit c = 2 := by rw [hm, hb, ← pow_two] at hprod; omega
      exact gap_two_from_small_deficit hn hc hD (hm.symm ▸ ho)
    let d := sparse r r 1 2 0
    have hd : Represents n d := by
      apply sparse_rep (by decide) (by omega) (by omega)
      simpa [pow_two] using hval
    have hwidth : d.parts + d.largest = c.parts + c.largest := by
      dsimp [d, sparse]
      omega
    have hclean : CleanBefore d (r - 1) := clean_sparse (by decide)
    have hrepeat : repeatAt d (r - 1) = 2 := by
      simpa [d] using (repeat_sparse (k := r) (b := r) (x := 2) (r := 0)
        (show 1 ≤ 1 by decide) (show 1 < r by omega))
    have hrect : (r - 1) * (r + 1) = n + 1 := by
      have h : (r - 1) * (r + 1) + (r + 1) = r * (r + 1) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, show r - 1 + 1 = r by omega]
      nlinarith
    have hDc : deficit c = 1 := by
      have hcOr : c.parts = r - 1 ∨ c.parts = r + 1 := by omega
      rcases hcOr with hl | hu
      · have hb : c.largest = r + 1 := by omega
        rw [hl, hb, hrect] at hprod
        omega
      · have hb : c.largest = r - 1 := by omega
        rw [hu, hb, Nat.mul_comm, hrect] at hprod
        omega
    have hpar : Odd (c.parts - 1) := by
      rw [Nat.odd_iff] at ho ⊢
      omega
    have heven : Even (r - 1) := by
      rw [Nat.even_iff]
      rw [Nat.odd_iff] at ho
      omega
    have hcClean : CleanBefore c (c.parts - 1) := clean_of_bound c (by omega) (by omega)
    have hcR : repeatAt c (c.parts - 1) = 1 := by
      rw [repeatAt, if_neg (by omega), show c.parts - (c.parts - 1) = 1 by omega]
      exact deficit_one (by omega) hDc
    exfalso
    apply hc.2 d hd
    exact earlier_opposite hwidth (by omega) (by change r - 1 ≤ r; omega)
      (by omega) (by omega) hclean hcClean heven hpar (by omega) (by omega)

end OMA.P_oeis_a227761

open OMA.P_oeis_a227761 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227761.main := by
  intro n hn c hc
  exact ⟨gapTwo_positions hn hc, fun ⟨r, hr, hval⟩ => positions_gapTwo hn hc hr hval⟩
