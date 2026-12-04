import OMAStatements.S_mo_385441
import Mathlib
open Set Metric MeasureTheory Function
open scoped ENNReal

namespace OMA.P_mo_385441

open OMA.S_mo_385441

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem volume_scale {n : ℕ} (x y : Space n) {a r : ℝ} (ha : 0 < a) :
    volume (ball y (a * r)) = ENNReal.ofReal a ^ n * volume (ball x r) := by
  rw [Measure.addHaar_ball_mul_of_pos volume y ha r, finrank_euclideanSpace,
    Fintype.card_fin, ENNReal.ofReal_pow ha.le, Measure.addHaar_ball_center volume x]

private theorem frontier_in_ball {n : ℕ} {D : Set (Space n)} (hD : IsOpen D)
    {c : Space n} {s : ℝ} (hs : 0 < s) (hc : c ∉ D)
    (hinter : (ball c s ∩ D).Nonempty) : (ball c s ∩ frontier D).Nonempty := by
  by_contra hn
  have hsub : closure D ∩ ball c s ⊆ D := by
    intro z hz
    by_contra hnot
    have hf : z ∈ frontier D := by
      simpa only [frontier, hD.interior_eq, mem_sdiff] using And.intro hz.1 hnot
    exact hn ⟨z, hz.2, hf⟩
  have hp : IsPreconnected (ball c s) := (convex_ball c s).isPreconnected
  exact hc (hp.subset_of_closure_inter_subset hD hinter hsub (mem_ball_self hs))

/- The half-radius holes retain a buffer from the complement. -/
private theorem layer {n : ℕ} (D C : Set (Space n)) {b s : ℝ}
    (hb : 0 < b) (hs : 0 < s)
    (holes : ∀ c ∈ C, ∃ y, ball y (2 * b * s) ⊆ ball c s ∩ D) :
    ∃ U : Set (Space n), IsOpen U ∧
      (∀ p ∈ U, ∃ c ∈ C, dist p c < s) ∧
      (∀ p ∈ U, ∀ c ∉ D, b * s ≤ dist p c) ∧
      ENNReal.ofReal (b / 4) ^ n * volume C ≤ volume U := by
  classical
  obtain ⟨I, hIC, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball C id (fun _ => s) s
      (fun _ _ => le_rfl) 4 (by norm_num)
  have hcount : I.Countable := hdisj.countable_of_nonempty_interior (by
    intro c _
    simpa only [id_eq, isOpen_ball.interior_eq] using ⟨c, mem_ball_self hs⟩)
  let : Countable I := hcount.to_subtype
  choose z hz using fun i : I => holes i.1 (hIC i.2)
  have hsmall (i : I) : ball (z i) (b * s) ⊆ ball i.1 s :=
    (ball_subset_ball (by nlinarith)).trans (fun _ hp => (hz i hp).1)
  let U := ⋃ i : I, ball (z i) (b * s)
  refine ⟨U, isOpen_iUnion (fun _ => isOpen_ball), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact ⟨i.1, hIC i.2, hsmall i hi⟩
  · intro p hp c hc
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have hpi : dist p (z i) < b * s := hi
    by_contra! h
    have hci : c ∈ ball (z i) (2 * b * s) := by
      rw [mem_ball]
      calc
        dist c (z i) ≤ dist c p + dist p (z i) := dist_triangle _ _ _
        _ < 2 * b * s := by rw [dist_comm c p]; linarith
    exact hc (hz i hci).2
  · have hcI : C ⊆ ⋃ i : I, ball i.1 (4 * s) := by
      intro c hc
      obtain ⟨i, hi, hci⟩ := hcover c hc
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hci (mem_ball_self hs)⟩
    have hpair : Pairwise (Disjoint on fun i : I => ball (z i) (b * s)) := by
      intro i j hij
      exact (hdisj i.2 j.2 (Subtype.val_injective.ne hij)).mono (hsmall i) (hsmall j)
    calc
      ENNReal.ofReal (b / 4) ^ n * volume C ≤
          ENNReal.ofReal (b / 4) ^ n * (∑' i : I, volume (ball i.1 (4 * s))) := by
        gcongr
        exact (measure_mono hcI).trans (measure_iUnion_le _)
      _ = ∑' i : I, volume (ball (z i) (b * s)) := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro i
        have hrad : b * s = (b / 4) * (4 * s) := by ring
        rw [hrad, volume_scale i.1 (z i) (by positivity : 0 < b / 4)]
      _ = volume U := (measure_iUnion hpair (fun _ => isOpen_ball.measurableSet)).symm

private theorem corkscrew_to_density {n : ℕ} {D : Set (Space n)}
    (h : Corkscrew D Dᶜ) : ExteriorDensity D := by
  obtain ⟨a, R, ha, hR, h⟩ := h
  refine ⟨a ^ n, R, pow_pos ha _, hR, ?_⟩
  intro x hx r hr hrR
  obtain ⟨y, hy⟩ := h x hx r hr hrR
  rw [ENNReal.ofReal_pow ha.le, ← volume_scale x y ha]
  exact measure_mono hy

private theorem density_to_corkscrew {n : ℕ} {D : Set (Space n)} (hD : IsOpen D)
    (hin : Corkscrew D D) (hd : ExteriorDensity D) : Corkscrew D Dᶜ := by
  classical
  obtain ⟨a₀, RI, ha₀, hRI, hI⟩ := hin
  obtain ⟨c, RD, hc, hRD, hDens⟩ := hd
  let a := min a₀ 1
  have ha : 0 < a := lt_min ha₀ zero_lt_one
  have ha1 : a ≤ 1 := min_le_right _ _
  let b := a / 4
  have hb : 0 < b := by dsimp [b]; positivity
  let q := b / 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by dsimp [q, b]; linarith
  have hqb : q < b := by dsimp [q]; linarith
  let k := ENNReal.ofReal (b / 4) ^ n
  let w := k * (ENNReal.ofReal c * ENNReal.ofReal (1 / 2 : ℝ) ^ n)
  have hw : 0 < w := by dsimp [w, k]; positivity
  have hwtop : w ≠ ⊤ := by dsimp [w, k]; finiteness
  have hwreal : 0 < w.toReal := ENNReal.toReal_pos hw.ne' hwtop
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / w.toReal)
  have hNw : 1 < (N : ℝ≥0∞) * w := by
    have ht : (N : ℝ≥0∞) * w ≠ ⊤ := ENNReal.mul_ne_top (by simp) hwtop
    apply (ENNReal.toReal_lt_toReal (by simp) ht).mp
    simpa only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast] using
      (div_lt_iff₀ hwreal).mp hN
  -- Choose one scale for each disjoint layer needed for the volume contradiction.
  let δ := (1 / 8 : ℝ) * q ^ N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, min RI RD, hδ, lt_min hRI hRD, ?_⟩
  intro x hx r hr hrR
  by_contra hnone
  let C : Set (Space n) := ball x (r / 2) \ D
  let scale (i : ℕ) := r / 4 * q ^ i
  have hpos i : 0 < scale i := by dsimp [scale]; positivity
  have hbound i : scale i ≤ r / 4 := by
    dsimp [scale]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq.le hq1)
  have hδscale (i : Fin N) : δ * r ≤ scale i / 2 := by
    have hp : q ^ N ≤ q ^ (i : ℕ) := pow_right_anti₀ hq.le hq1 i.isLt.le
    dsimp [δ, scale]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hp)]
  have hsep {i j : Fin N} (hij : i < j) : scale j < b * scale i := by
    have hp : q ^ (j : ℕ) ≤ q ^ ((i : ℕ) + 1) :=
      pow_right_anti₀ hq.le hq1 (Nat.succ_le_of_lt hij)
    have hm : scale j ≤ q * scale i := by
      dsimp [scale]
      rw [pow_succ'] at hp
      calc
        r / 4 * q ^ (j : ℕ) ≤ r / 4 * (q * q ^ (i : ℕ)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ = q * (r / 4 * q ^ (i : ℕ)) := by ring
    exact hm.trans_lt (mul_lt_mul_of_pos_right hqb (hpos i))
  have holes (i : Fin N) : ∀ p ∈ C, ∃ y, ball y (2 * b * scale i) ⊆ ball p (scale i) ∩ D := by
    intro p hp
    have hpx : dist p x < r / 2 := hp.1
    have hsmall : ball p (δ * r) ⊆ ball x r := by
      apply ball_subset_ball'
      linarith [hδscale i, hbound i]
    have hinter : (ball p (δ * r) ∩ D).Nonempty := by
      by_contra hn
      apply hnone
      refine ⟨p, ?_⟩
      intro z hz
      exact ⟨hsmall hz, fun hzD => hn ⟨z, hz, hzD⟩⟩
    obtain ⟨z, hzp, hzF⟩ := frontier_in_ball hD (mul_pos hδ hr) hp.2 hinter
    have hzp' : dist z p < δ * r := hzp
    have hsRI : scale i / 2 ≤ RI :=
      le_trans (by linarith [hbound i]) (hrR.trans (min_le_left _ _))
    obtain ⟨y, hy⟩ := hI z hzF (scale i / 2) (by positivity) hsRI
    have hy' : ball y (2 * b * scale i) ⊆ ball z (scale i / 2) ∩ D := by
      apply (ball_subset_ball ?_).trans hy
      have hab : 2 * b * scale i = a * (scale i / 2) := by dsimp [b]; ring
      rw [hab]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    refine ⟨y, fun v hv => ⟨?_, (hy' hv).2⟩⟩
    have hsub : ball z (scale i / 2) ⊆ ball p (scale i) := by
      apply ball_subset_ball'
      linarith [hδscale i]
    exact hsub (hy' hv).1
  choose U hUopen hUnear hUfar hUvolume using
    fun i : Fin N => layer D C hb (hpos i) (holes i)
  have hUsub : (⋃ i, U i) ⊆ ball x r := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨z, hz, hpz⟩ := hUnear i p hi
    have hzx : dist z x < r / 2 := hz.1
    rw [mem_ball]
    exact (dist_triangle p z x).trans_lt (by linarith [hbound i])
  have hUdisj' {i j : Fin N} (hij : i < j) : Disjoint (U i) (U j) := by
    refine Set.disjoint_left.mpr ?_
    intro p hpi hpj
    obtain ⟨z, hz, hpz⟩ := hUnear j p hpj
    exact (not_lt_of_ge (hUfar i p hpi z hz.2)) (hpz.trans (hsep hij))
  have hUdisj : Pairwise (Disjoint on U) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hUdisj' h
    · exact (hUdisj' h).symm
  have hrhalf : r / 2 ≤ RD := le_trans (by linarith) (hrR.trans (min_le_right _ _))
  have hvolC : ENNReal.ofReal c * volume (ball x (r / 2)) ≤ volume C :=
    hDens x hx (r / 2) (by positivity) hrhalf
  have hvol (i : Fin N) : w * volume (ball x r) ≤ volume (U i) := by
    have hhalf : volume (ball x (r / 2)) =
        ENNReal.ofReal (1 / 2 : ℝ) ^ n * volume (ball x r) := by
      rw [show r / 2 = (1 / 2 : ℝ) * r by ring]
      exact volume_scale x x (by norm_num)
    calc
      w * volume (ball x r) = k * (ENNReal.ofReal c * volume (ball x (r / 2))) := by
        rw [hhalf]
        simp only [w, mul_assoc]
      _ ≤ k * volume C := by gcongr
      _ ≤ volume (U i) := hUvolume i
  have htotal : (N : ℝ≥0∞) * (w * volume (ball x r)) ≤ volume (ball x r) := by
    calc
      (N : ℝ≥0∞) * (w * volume (ball x r)) =
          ∑ i : Fin N, w * volume (ball x r) := by simp
      _ ≤ ∑ i : Fin N, volume (U i) := Finset.sum_le_sum fun i _ => hvol i
      _ = volume (⋃ i, U i) := by
        rw [measure_iUnion hUdisj (fun i => (hUopen i).measurableSet), tsum_fintype]
      _ ≤ volume (ball x r) := measure_mono hUsub
  have hVpos := measure_ball_pos volume x hr
  have hVtop : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hstrict : volume (ball x r) < (N : ℝ≥0∞) * (w * volume (ball x r)) := by
    simpa only [one_mul, mul_assoc] using
      (ENNReal.mul_lt_mul_left hVpos.ne' hVtop hNw)
  exact (not_lt_of_ge htotal) hstrict

end OMA.P_mo_385441

theorem OMA.solution : type_of% @OMA.S_mo_385441.main := by
  intro n D hD hi
  exact ⟨OMA.P_mo_385441.corkscrew_to_density, OMA.P_mo_385441.density_to_corkscrew hD hi⟩
