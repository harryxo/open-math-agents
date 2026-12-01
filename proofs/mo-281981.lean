import OMAStatements.S_mo_281981
import Mathlib

namespace OMA.P_mo_281981

open scoped BigOperators
open Set MeasureTheory WithLp OMA.S_mo_281981

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def level (s ε : ℝ) (j : ℕ) : ℝ :=
  ((1 + ε / 3) ^ j - 1) / s

private noncomputable def grid (s ε : ℝ) (m : ℕ) : Finset ℝ := by
  classical
  exact ((Finset.range (m + 1)).image (level s ε)) ∪
    ((Finset.range (m + 1)).image (fun j => -level s ε j))

private lemma grid_card (s ε : ℝ) (m : ℕ) : (grid s ε m).card ≤ 2 * (m + 1) := by
  classical
  unfold grid
  calc
    _ ≤ ((Finset.range (m + 1)).image (level s ε)).card +
        ((Finset.range (m + 1)).image (fun j => -level s ε j)).card :=
      Finset.card_union_le _ _
    _ ≤ (m + 1) + (m + 1) := by
      simpa only [Finset.card_range] using
        (add_le_add (Finset.card_image_le (s := Finset.range (m + 1)) (f := level s ε))
          (Finset.card_image_le (s := Finset.range (m + 1)) (f := fun j => -level s ε j)))
    _ = _ := by omega

private lemma grid_approx {s ε : ℝ} {m : ℕ} (hs : 0 < s) (he : 0 < ε)
    (hm : 1 + s ≤ (1 + ε / 3) ^ m) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ y ∈ grid s ε m, |x - y| ≤ (ε / 3) * (|x| + 1 / s) := by
  classical
  let r := 1 + ε / 3
  have hthreshold : 1 + s * |x| ≤ r ^ m := by
    exact (by linarith [mul_le_mul_of_nonneg_left hx hs.le] : 1 + s * |x| ≤ 1 + s).trans hm
  -- Round the magnitude down to the last grid level below it.
  let P (j : ℕ) := 1 + s * |x| ≤ r ^ j
  have hex : ∃ j, P j := ⟨m, hthreshold⟩
  have hk := Nat.find_min' hex (show P m from hthreshold)
  have hspec : 1 + s * |x| ≤ r ^ Nat.find hex := Nat.find_spec hex
  have hselect : ∃ j < m + 1, level s ε j ≤ |x| ∧
      |x| - level s ε j ≤ (ε / 3) * (|x| + 1 / s) := by
    cases hfind : Nat.find hex with
    | zero =>
      rw [hfind, pow_zero] at hspec
      have hp : s * |x| ≤ 0 := by linarith
      have hxzero : |x| = 0 := by
        by_contra hne
        exact (not_lt_of_ge hp) (mul_pos hs (lt_of_le_of_ne (abs_nonneg x) (Ne.symm hne)))
      exact ⟨0, by omega, by simp [level, hxzero], by simp [level, hxzero]; positivity⟩
    | succ j =>
      have hprev : r ^ j < 1 + s * |x| :=
        lt_of_not_ge (Nat.find_min hex (m := j) (by omega))
      have hj : j < m + 1 := by omega
      have hv : level s ε j ≤ |x| := (div_le_iff₀ hs).2 (by
        change r ^ j - 1 ≤ |x| * s
        linarith [mul_comm s |x|])
      rw [hfind, pow_succ] at hspec
      have hstep : 1 + s * |x| - r ^ j ≤ r ^ j * (ε / 3) := by
        change 1 + s * |x| ≤ r ^ j * (1 + ε / 3) at hspec
        linarith only [hspec, mul_add (r ^ j) 1 (ε / 3), mul_one (r ^ j)]
      have hscale : (ε / 3) * (|x| + 1 / s) * s = (1 + s * |x|) * (ε / 3) := by
        field_simp
        ring
      refine ⟨j, hj, hv, ?_⟩
      have hdiff : |x| - level s ε j = (1 + s * |x| - r ^ j) / s := by
        unfold level
        change |x| - (r ^ j - 1) / s = _
        field_simp
        ring
      rw [hdiff]
      exact (div_le_iff₀ hs).2 (hscale.symm ▸
        hstep.trans (mul_le_mul_of_nonneg_right hprev.le (by positivity)))
  obtain ⟨j, hj, hv, herror⟩ := hselect
  by_cases hx0 : 0 ≤ x
  · refine ⟨level s ε j, Finset.mem_union.mpr (Or.inl ?_), ?_⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · have hpos : 0 ≤ x - level s ε j := sub_nonneg.mpr (by simpa [abs_of_nonneg hx0] using hv)
      simpa only [abs_of_nonneg hpos, abs_of_nonneg hx0] using herror
  · refine ⟨-level s ε j, Finset.mem_union.mpr (Or.inr ?_), ?_⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · have hxneg : x < 0 := lt_of_not_ge hx0
      have hneg : x - -level s ε j ≤ 0 := by rw [abs_of_neg hxneg] at hv; linarith
      rw [abs_of_nonpos hneg]
      convert herror using 1
      rw [abs_of_neg hxneg]
      ring

private lemma grid_covers {n : ℕ} (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    Covers (fun _ : Fin n => grid (Real.sqrt n) ε (steps n ε)) ε := by
  classical
  let s := Real.sqrt (n : ℝ)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < s := Real.sqrt_pos.2 hnR
  have hrs : 0 < 1 + ε / 3 := by positivity
  have hlog : 0 < Real.log (1 + ε / 3) := Real.log_pos (by linarith)
  have hthreshold : 1 + s ≤ (1 + ε / 3) ^ steps n ε := by
    apply (Real.log_le_log_iff (by positivity) (pow_pos hrs _)).1
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog).1 (Nat.le_ceil _)
  intro x hx
  have hcoord (i : Fin n) : |x i| ≤ 1 := by
    simpa [Real.norm_eq_abs, hx] using PiLp.norm_apply_le x i
  choose a ha herror using fun i => grid_approx hs he hthreshold (hcoord i)
  let y : Vec n := toLp 2 a
  refine ⟨y, ha, ?_⟩
  have hxsum : ∑ i, |x i| ^ 2 = 1 := by
    simpa [hx, Real.norm_eq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) x).symm
  have hscale : (n : ℝ) * (1 / s) ^ 2 = 1 := by
    have hsq : s ^ 2 = n := Real.sq_sqrt hnR.le
    rw [one_div, inv_pow, hsq, mul_inv_cancel₀ hnR.ne']
  have hsq : dist x y ^ 2 ≤ (ε / 3) ^ 2 * 4 := by
    rw [PiLp.dist_sq_eq_of_L2]
    calc
      _ ≤ ∑ i : Fin n, (ε / 3) ^ 2 * (2 * |x i| ^ 2 + 2 * (1 / s) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.dist_eq]
        calc
          _ ≤ ((ε / 3) * (|x i| + 1 / s)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (herror i) 2
          _ = (ε / 3) ^ 2 * (|x i| + 1 / s) ^ 2 := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|x i| - 1 / s)]) (sq_nonneg _)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hxsum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        linarith only [hscale, mul_left_comm (n : ℝ) 2 ((1 / s) ^ 2)]
  have hlt : dist x y ^ 2 < ε ^ 2 := by nlinarith [sq_pos_of_pos he]
  exact (sq_lt_sq₀ dist_nonneg he.le).1 hlt

private lemma coordinate_on_sphere {n : ℕ} (hn : 2 ≤ n) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : ∃ x : Vec n, ‖x‖ = 1 ∧ x i = t := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := exists_ne i
  let b := Real.sqrt (1 - t ^ 2)
  let x : Vec n := toLp 2 (fun k => if k = i then t else if k = j then b else 0)
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [ht.1] : 0 ≤ 1 + t)]
  have hb : b ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ht2)
  refine ⟨x, ?_, by simp [x]⟩
  apply (sq_eq_sq₀ (norm_nonneg x) (zero_le_one : 0 ≤ (1 : ℝ))).1
  rw [PiLp.norm_sq_eq_of_L2]
  have hterm (k : Fin n) : ‖x k‖ ^ 2 =
      (if k = i then t ^ 2 else 0) + (if k = j then b ^ 2 else 0) := by
    by_cases hki : k = i
    · subst k
      simp [x, hj.symm, Real.norm_eq_abs, sq_abs]
    · by_cases hkj : k = j <;> simp [x, hki, hkj, hj, Real.norm_eq_abs, sq_abs]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hb]
  ring

private lemma cover_lower {n : ℕ} (hn : 2 ≤ n) {A : Fin n → Finset ℝ} {ε : ℝ}
    (he : 0 < ε) (hA : Covers A ε) : (n : ℝ) / ε ≤ (cost A : ℝ) := by
  have hcard (i : Fin n) : 1 / ε ≤ ((A i).card : ℝ) := by
    have hsub : Icc (-1 : ℝ) 1 ⊆ ⋃ a ∈ A i, Metric.ball a ε := by
      intro t ht
      obtain ⟨x, hx, hxi⟩ := coordinate_on_sphere hn i ht
      obtain ⟨y, hy, hdist⟩ := hA x hx
      refine mem_iUnion.2 ⟨y i, mem_iUnion.2 ⟨hy i, ?_⟩⟩
      rw [Metric.mem_ball, ← hxi]
      exact (PiLp.dist_apply_le x y i).trans_lt hdist
    have hvol := (measure_mono (μ := volume) hsub).trans
      (measure_biUnion_finset_le (μ := volume) (A i) (fun a => Metric.ball a ε))
    simp only [Real.volume_Icc, Real.volume_ball, Finset.sum_const, ← ENNReal.ofReal_nsmul] at hvol
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hvol
    rw [nsmul_eq_mul] at hreal
    exact (div_le_iff₀ he).2 (by nlinarith only [hreal])
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcard i
  simpa [cost, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using hsum

private lemma norm_fin_one (x : Vec 1) : ‖x‖ = |x 0| := by
  apply (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg _)).1
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs]

private lemma min_dim_one {A : Fin 1 → Finset ℝ} {ε : ℝ} (he : 0 < ε)
    (hA : Covers A ε) (hmin : ∀ B : Fin 1 → Finset ℝ, Covers B ε → cost A ≤ cost B) :
    cost A = if ε ≤ 1 then 2 else 1 := by
  classical
  let p (r : ℝ) : Vec 1 := toLp 2 (fun _ => r)
  have hp (r : ℝ) : ‖p r‖ = |r| := norm_fin_one (p r)
  obtain ⟨u, hu, hdu⟩ := hA (p 1) (by simp [hp])
  by_cases he1 : ε ≤ 1
  · rw [if_pos he1]
    have hupper : cost A ≤ 2 := by
      refine (hmin (fun _ => {-1, 1}) ?_).trans (by norm_num [cost])
      intro x hx
      have hx0 : x 0 = 1 ∨ x 0 = -1 := by
        apply (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp
        simpa [norm_fin_one] using hx
      exact ⟨x, fun i => by fin_cases i; rcases hx0 with h | h <;> simp [h], by simpa using he⟩
    have hlower : 2 ≤ cost A := by
      obtain ⟨v, hv, hdv⟩ := hA (p (-1)) (by simp [hp])
      have hne : u 0 ≠ v 0 := by
        intro huv
        have hu0 : |1 - u 0| < ε := by
          simpa [Real.dist_eq, p] using (PiLp.dist_apply_le (p 1) u 0).trans_lt hdu
        have hv0 : |-1 - v 0| < ε := by
          simpa [Real.dist_eq, p] using (PiLp.dist_apply_le (p (-1)) v 0).trans_lt hdv
        have hu1 := (abs_lt.mp hu0).2
        have hv1 := (abs_lt.mp hv0).1
        linarith
      have hcard := Finset.one_lt_card.mpr ⟨u 0, hu 0, v 0, hv 0, hne⟩
      simpa [cost] using Nat.succ_le_iff.mpr hcard
    exact le_antisymm hupper hlower
  · rw [if_neg he1]
    have hupper : cost A ≤ 1 := by
      refine (hmin (fun _ => {0}) ?_).trans (by simp [cost])
      intro x hx
      refine ⟨0, by simp, ?_⟩
      simpa [hx] using lt_of_not_ge he1
    have hlower : 1 ≤ cost A := by
      simpa [cost] using Finset.card_pos.mpr ⟨u 0, hu 0⟩
    exact le_antisymm hupper hlower

end OMA.P_mo_281981

open OMA.S_mo_281981 OMA.P_mo_281981

theorem OMA.solution : type_of% @OMA.S_mo_281981.main := by
  classical
  intro n hn ε he
  let G : Fin n → Finset ℝ := fun _ => grid (Real.sqrt n) ε (steps n ε)
  have hG : Covers G ε := grid_covers hn he
  have hex : ∃ k, ∃ B : Fin n → Finset ℝ, Covers B ε ∧ cost B = k :=
    ⟨cost G, G, hG, rfl⟩
  obtain ⟨A, hA, hsize⟩ := Nat.find_spec hex
  have hmin (B : Fin n → Finset ℝ) (hB : Covers B ε) : cost A ≤ cost B :=
    hsize ▸ Nat.find_min' hex ⟨B, hB, rfl⟩
  refine ⟨A, hA, hmin, ?_, fun h => cover_lower h he hA, ?_⟩
  · have hg : cost G = n * (grid (Real.sqrt n) ε (steps n ε)).card := by
      simp [cost, G]
    exact (hmin G hG).trans (hg ▸ Nat.mul_le_mul_left n (grid_card _ _ _))
  · intro h
    subst n
    exact min_dim_one he hA hmin
