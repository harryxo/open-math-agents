import OMAStatements.S_mo_271214
import Mathlib

namespace OMA.P_mo_271214

open Set Metric Filter Cardinal OMA.S_mo_271214
open scoped BigOperators Cardinal Topology

universe u

private lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private lemma refine_ball {X : Type u} [MetricSpace X] {k : ℕ} (hD : Doubling X k)
    (j : ℕ) (x : X) (r : ℝ) (hr : 0 < r) :
    ∃ S : Finset X, S.card ≤ k ^ j ∧ Covers S (r * radius j) (ball x r) := by
  classical
  induction j generalizing x r with
  | zero => exact ⟨{x}, by simp, fun y hy => ⟨x, by simp, by simpa [radius] using hy⟩⟩
  | succ j ih =>
    obtain ⟨A, hA, hAc⟩ := hD x r hr
    choose B hB hBc using fun a : X => ih a (r / 2) (by positivity)
    refine ⟨A.biUnion B, ?_, ?_⟩
    · calc
        _ ≤ ∑ a ∈ A, (B a).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ A, k ^ j := Finset.sum_le_sum fun a _ => hB a
        _ = A.card * k ^ j := by simp
        _ ≤ k ^ (j + 1) := by
          rw [pow_succ, mul_comm (k ^ j) k]
          exact Nat.mul_le_mul_right _ hA
    · intro y hy
      obtain ⟨a, ha, hya⟩ := hAc y hy
      obtain ⟨b, hb, hyb⟩ := hBc a y hya
      refine ⟨b, Finset.mem_biUnion.2 ⟨a, ha, hb⟩, ?_⟩
      have hrad : r / 2 * radius j = r * radius (j + 1) := by
        simp [radius, pow_succ, div_eq_mul_inv]
        ring
      rwa [hrad] at hyb

private lemma sum_radius_le_one (t : Finset ℕ) : ∑ j ∈ t, radius (j + 1) ≤ 1 := by
  calc
    _ = ∑ j ∈ t, (1 : ℝ) / 2 / 2 ^ j := by
      apply Finset.sum_congr rfl
      intro j _
      simp [radius, pow_succ, div_eq_mul_inv]
      ring
    _ ≤ ∑' j : ℕ, (1 : ℝ) / 2 / 2 ^ j :=
      (summable_geometric_two' 1).sum_le_tsum t (by intro j hj; positivity)
    _ = _ := tsum_geometric_two' 1

private lemma not_countable_of_growth {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {k : ℕ} (hk : 2 ≤ k) (hD : Doubling X k) {c : ℝ} (hc : 0 < c) {N : ℕ}
    (hg : ∀ n ≥ N, ∀ S : Finset X, Covers S (radius n) univ → c * (k : ℝ) ^ n ≤ (S.card : ℝ)) :
    ¬ Countable X := by
  classical
  intro hct
  obtain ⟨f, hf⟩ := exists_surjective_nat X
  have hzero : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsmall : ∀ᶠ n in atTop, radius n < c := hzero.eventually (Iio_mem_nhds hc)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hsmall
  let m (i : ℕ) := M + (i + 1)
  have hwhole : (univ : Set X) ⊆ ⋃ i, ball (f i) (radius (m i)) := by
    intro x _
    obtain ⟨i, rfl⟩ := hf x
    exact mem_iUnion.2 ⟨i, mem_ball_self (radius_pos _)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun i => ball (f i) (radius (m i))) (fun _ => isOpen_ball) hwhole
  let n := max N (t.sup m)
  have hmn (i : ℕ) (hi : i ∈ t) : m i ≤ n := (Finset.le_sup hi).trans (le_max_right _ _)
  choose S hS hSc using fun i : ℕ =>
    refine_ball hD (n - m i) (f i) (radius (m i)) (radius_pos _)
  let U := t.biUnion S
  have hU : Covers U (radius n) univ := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    obtain ⟨a, ha, hxa⟩ := hSc i x hxi
    have hr : radius (m i) * radius (n - m i) = radius n := by
      unfold radius
      rw [← pow_add, Nat.add_sub_of_le (hmn i hi)]
    exact ⟨a, Finset.mem_biUnion.2 ⟨i, hi, ha⟩, hr ▸ hxa⟩
  have hcard : U.card ≤ ∑ i ∈ t, k ^ (n - m i) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hS i)
  have hkR : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := by linarith
  have hinv : (k : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hkR
  have hsum : ∑ i ∈ t, (k : ℝ)⁻¹ ^ m i < c := by
    calc
      _ ≤ ∑ i ∈ t, radius (m i) := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (inv_nonneg.mpr hkpos.le) hinv _
      _ = radius M * ∑ i ∈ t, radius (i + 1) := by
        simp [m, radius, pow_add, Finset.mul_sum]
      _ ≤ radius M * 1 := mul_le_mul_of_nonneg_left (sum_radius_le_one t) (radius_pos M).le
      _ < c := by simpa using hM M le_rfl
  have hfactor (i : ℕ) (hi : i ∈ t) :
      (k : ℝ) ^ (n - m i) = (k : ℝ) ^ n * (k : ℝ)⁻¹ ^ m i := by
    rw [inv_pow, ← div_eq_mul_inv]
    apply (eq_div_iff (pow_ne_zero _ hkpos.ne')).2
    rw [← pow_add, Nat.sub_add_cancel (hmn i hi)]
  have hlow := hg n (le_max_left _ _) U hU
  have hu : (U.card : ℝ) ≤ ∑ i ∈ t, (k : ℝ) ^ (n - m i) := by exact_mod_cast hcard
  have hupper : (U.card : ℝ) < c * (k : ℝ) ^ n := by
    calc
      _ ≤ ∑ i ∈ t, (k : ℝ) ^ (n - m i) := hu
      _ = (k : ℝ) ^ n * ∑ i ∈ t, (k : ℝ)⁻¹ ^ m i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hfactor
      _ < _ := by simpa only [mul_comm c] using mul_lt_mul_of_pos_left hsum (pow_pos hkpos _)
  exact (not_lt_of_ge hlow) hupper

private lemma continuum_of_not_countable (X : Type u) [MetricSpace X] [CompactSpace X]
    [Nonempty X] (hct : ¬ Countable X) : Cardinal.mk X = 𝔠 := by
  classical
  apply le_antisymm
  · obtain ⟨f, hf⟩ := TopologicalSpace.exists_dense_seq X
    have hinj : Function.Injective (fun (x : X) (i : ℕ) => dist x (f i)) := by
      intro x y hxy
      by_contra hne
      have hd : 0 < dist x y := dist_pos.mpr hne
      obtain ⟨i, hi⟩ := hf.exists_dist_lt x (show 0 < dist x y / 2 by positivity)
      have he : dist x (f i) = dist y (f i) := congrFun hxy i
      have htri := dist_triangle x (f i) y
      rw [dist_comm (f i) y, ← he] at htri
      linarith
    have hc : Cardinal.mk (ℕ → ℝ) = 𝔠 := by
      rw [← Cardinal.power_def, Cardinal.mk_real, Cardinal.mk_nat, Cardinal.continuum_power_aleph0]
    have hb := Cardinal.lift_mk_le'.2 (show Nonempty (X ↪ (ℕ → ℝ)) from ⟨⟨_, hinj⟩⟩)
    simpa only [Cardinal.lift_uzero, hc, Cardinal.lift_continuum] using hb
  · obtain ⟨D, hD, hne, _⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
      (C := (univ : Set X)) isClosed_univ (fun h => hct (countable_univ_iff.mp h))
    obtain ⟨g, _, _, hg⟩ := hD.exists_nat_bool_injection hne
    have hc : Cardinal.mk (ℕ → Bool) = 𝔠 := by
      rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0]
    have hb := Cardinal.lift_mk_le'.2 (show Nonempty ((ℕ → Bool) ↪ X) from ⟨⟨g, hg⟩⟩)
    simpa only [Cardinal.lift_uzero, hc, Cardinal.lift_continuum] using hb

end OMA.P_mo_271214

open Set OMA.S_mo_271214 OMA.P_mo_271214

theorem OMA.solution : type_of% @OMA.S_mo_271214.main := by
  classical
  intro X _ _ k hk hD
  rintro ⟨c, hc, N, hg⟩
  have : Nonempty X := by
    by_contra h
    have hcov : Covers ∅ (radius N) (univ : Set X) := fun x _ => (h ⟨x⟩).elim
    have hbad := hg N le_rfl ∅ hcov
    have hpos : 0 < c * (k : ℝ) ^ N := by
      have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      positivity
    exact (not_le_of_gt hpos) (by simpa using hbad)
  exact continuum_of_not_countable X (not_countable_of_growth hk hD hc hg)
