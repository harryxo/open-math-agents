import OMAStatements.S_mo_354503
import Mathlib

open OMA.S_mo_354503

namespace OMA.P_mo_354503

private theorem multichoose_succ_mul (s : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * Ring.multichoose s (n + 1) =
      (s + n) * Ring.multichoose s n := by
  have h := Ring.choose_add_smul_choose (s + (n : ℝ) - 1) n 1
  simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right,
    Nat.cast_add, Nat.cast_one, sub_add_cancel] at h
  rw [Ring.multichoose_eq, Ring.multichoose_eq, Nat.cast_add, Nat.cast_one]
  rw [show s + ((n : ℝ) + 1) - 1 = s + n by ring]
  exact h

private theorem coefficient_step {a : ℝ} (ha : 0 < a) (ha' : a < 1) (m : ℝ) (hm : 1 ≤ m) :
    ((m - 1) + (2 : ℝ) ^ a) * m ^ a ≤ m * (m + 1) ^ a := by
  have hmpos : 0 < m := by linarith
  have hweight : (m - 1) / m + 1 / m = 1 := by field_simp; ring
  have h := (Real.concaveOn_rpow ha.le ha'.le).2
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show 0 ≤ (m - 1) / m by positivity)
    (show 0 ≤ 1 / m by positivity) hweight
  change (m - 1) / m * (1 : ℝ) ^ a + 1 / m * (2 : ℝ) ^ a ≤
    ((m - 1) / m * 1 + 1 / m * 2) ^ a at h
  simp only [Real.one_rpow, mul_one] at h
  rw [show (m - 1) / m + 1 / m * 2 = (m + 1) / m by ring,
    Real.div_rpow (by positivity) hmpos.le] at h
  have hscaled := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (Real.rpow_pos_of_pos hmpos a)).mp h) hmpos.le
  calc
    ((m - 1) + (2 : ℝ) ^ a) * m ^ a =
        m * (((m - 1) / m + 1 / m * (2 : ℝ) ^ a) * m ^ a) := by
      field_simp [hmpos.ne']
    _ ≤ m * (m + 1) ^ a := hscaled

private theorem binomial_coeff_bound {a : ℝ} (ha : 0 < a) (ha' : a < 1) (n : ℕ) :
    0 ≤ Ring.multichoose ((2 : ℝ) ^ a) n ∧
      Ring.multichoose ((2 : ℝ) ^ a) n ≤ ((n : ℝ) + 1) ^ a := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ]
      have hn : 0 < (n : ℝ) + 1 := by positivity
      have hs : 0 ≤ (2 : ℝ) ^ a + n := by positivity
      have hstep := coefficient_step ha ha' ((n : ℝ) + 1)
        (le_add_of_nonneg_left (Nat.cast_nonneg n))
      rw [add_sub_cancel_right, add_comm (n : ℝ) ((2 : ℝ) ^ a)] at hstep
      have heq := multichoose_succ_mul ((2 : ℝ) ^ a) n
      constructor
      · apply nonneg_of_mul_nonneg_right _ hn
        rw [heq]
        exact mul_nonneg hs ih.1
      · apply le_of_mul_le_mul_left _ hn
        rw [heq]
        exact (mul_le_mul_of_nonneg_left ih.2 hs).trans hstep

private theorem coefficient_two_strict {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    Ring.multichoose ((2 : ℝ) ^ a) 2 < (3 : ℝ) ^ a := by
  have hc := (Real.strictConcaveOn_rpow ha ha').2
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ici 0 by norm_num) (by norm_num : (1 : ℝ) ≠ 2)
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : 0 < (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  change (1 / 2 : ℝ) * (1 : ℝ) ^ a + 1 / 2 * (2 : ℝ) ^ a <
    ((1 / 2 : ℝ) * 1 + 1 / 2 * 2) ^ a at hc
  rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * 2 = 3 / 2 by norm_num,
    Real.one_rpow, Real.div_rpow (by norm_num : 0 ≤ (3 : ℝ)) (by norm_num : 0 ≤ (2 : ℝ))] at hc
  have h := (lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) a)).1 hc
  have hr := multichoose_succ_mul ((2 : ℝ) ^ a) 1
  norm_num [Ring.multichoose_one_right] at hr
  nlinarith

private theorem local_bounds {a x : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hx : 0 < x) (hx' : x ≤ 1 / 2) :
    let factor := (1 - x) ^ ((2 : ℝ) ^ a) * ∑' n : ℕ, ((n : ℝ) + 1) ^ a * x ^ n
    1 < factor ∧ factor - 1 ≤ 8 * x ^ 2 := by
  let s := (2 : ℝ) ^ a
  let c : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ a
  let b : ℕ → ℝ := Ring.multichoose s
  let d : ℕ → ℝ := fun n => c n - b n
  have hx1 : x < 1 := by linarith
  have hball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Real.dist_eq, abs_of_pos hx] using hx1
  have hhalf : (1 / 2 : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    norm_num [Real.dist_eq]
  have hb : HasSum (fun n : ℕ => b n * x ^ n) (1 / (1 - x) ^ s) := by
    simpa [b, Ring.multichoose_eq, mul_comm] using
      (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero s).hasSum_sub hball
  have hcBound (n : ℕ) : c n ≤ (n : ℝ) + 1 := by
    conv_rhs => rw [← Real.rpow_one ((n : ℝ) + 1)]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg n)) ha'.le
  have hlinear : HasSum (fun n : ℕ => ((n : ℝ) + 1) * x ^ n) (1 / (1 - x) ^ 2) := by
    simpa [mul_comm] using Real.one_div_one_sub_sq_hasFPowerSeriesOnBall_zero.hasSum_sub hball
  have hc : Summable (fun n : ℕ => c n * x ^ n) :=
    Summable.of_nonneg_of_le (fun n => by dsimp [c]; positivity)
      (fun n => mul_le_mul_of_nonneg_right (hcBound n) (by positivity)) hlinear.summable
  have hd (n : ℕ) : 0 ≤ d n ∧ d n ≤ (n : ℝ) + 1 := by
    have hn := binomial_coeff_bound ha ha' n
    change 0 ≤ c n - b n ∧ c n - b n ≤ _
    exact ⟨sub_nonneg.mpr hn.2, (sub_le_self _ hn.1).trans (hcBound n)⟩
  have hzero : d 0 = 0 := by simp [d, c, b]
  have hone : d 1 = 0 := by norm_num [d, c, b, s, Ring.multichoose_one_right]
  have htwo : 0 < d 2 := by
    simpa [d, c, b, s, show (2 : ℝ) + 1 = 3 by norm_num] using
      sub_pos.mpr (coefficient_two_strict ha ha')
  have hdiff : HasSum (fun n : ℕ => d n * x ^ n)
      ((∑' n : ℕ, c n * x ^ n) - 1 / (1 - x) ^ s) := by
    simpa [d, sub_mul] using hc.hasSum.sub hb
  have hmajorant : HasSum (fun n : ℕ => ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ n) 8 := by
    have h := (Real.hasFPowerSeriesOnBall_ofScalars_mul_add_zero 1 3).hasSum_sub hhalf
    norm_num [mul_comm] at h
    simpa [mul_comm] using h
  have htail_le (n : ℕ) : d (n + 2) * x ^ n ≤ ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ n := by
    have h := (hd (n + 2)).2
    push_cast at h
    have h' : d (n + 2) ≤ (n : ℝ) + 3 := by linarith
    exact mul_le_mul h' (pow_le_pow_left₀ hx.le hx' _) (by positivity) (by positivity)
  have htail : Summable (fun n : ℕ => d (n + 2) * x ^ n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hd _).1 (by positivity))
      htail_le hmajorant.summable
  let tail := ∑' n : ℕ, d (n + 2) * x ^ n
  have htail_pos : 0 < tail := by
    refine lt_of_lt_of_le htwo ?_
    simpa [tail] using htail.le_tsum 0 (fun n _ => mul_nonneg (hd _).1 (by positivity))
  have htail_bound : tail ≤ 8 := by
    rw [← hmajorant.tsum_eq]
    exact htail.tsum_le_tsum htail_le hmajorant.summable
  have hshift :
      (∑' n : ℕ, d n * x ^ n) = x ^ 2 * tail := by
    rw [← hdiff.summable.sum_add_tsum_nat_add 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hzero, hone, zero_mul, zero_add]
    rw [show x ^ 2 * tail = ∑' n : ℕ, x ^ 2 * (d (n + 2) * x ^ n) by
      exact (tsum_mul_left).symm]
    exact tsum_congr fun n => by rw [pow_add]; ring
  have hspos : 0 < s := by dsimp [s]; positivity
  have hbase : 0 < (1 - x) ^ s := by positivity
  have hbase_le : (1 - x) ^ s ≤ 1 := by
    conv_rhs => rw [← Real.one_rpow s]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hspos.le
  have hseries : (∑' n : ℕ, c n * x ^ n) = 1 / (1 - x) ^ s + x ^ 2 * tail := by
    have heq := hdiff.tsum_eq
    rw [hshift] at heq
    linarith
  change 1 < (1 - x) ^ s * (∑' n : ℕ, c n * x ^ n) ∧
    (1 - x) ^ s * (∑' n : ℕ, c n * x ^ n) - 1 ≤ 8 * x ^ 2
  rw [hseries, mul_add, show (1 - x) ^ s * (1 / (1 - x) ^ s) = 1 by
    field_simp [hbase.ne']]
  constructor
  · have : 0 < (1 - x) ^ s * (x ^ 2 * tail) := by positivity
    linarith
  · have hscaled := mul_le_mul hbase_le
      (mul_le_mul_of_nonneg_left htail_bound (sq_nonneg x))
      (mul_nonneg (sq_nonneg x) htail_pos.le) (by norm_num : 0 ≤ (1 : ℝ))
    linarith

theorem bound (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    Multipliable (eulerFactor a) ∧ (Real.Gamma ((2 : ℝ) ^ a))⁻¹ < divisorMomentConstant a := by
  have hlocal (p : Nat.Primes) :
      1 < eulerFactor a p ∧ eulerFactor a p - 1 ≤ 8 * (((p : ℕ) : ℝ)⁻¹) ^ 2 := by
    have hp : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.two_le
    have hp0 : 0 < ((p : ℕ) : ℝ) := by linarith
    have hinv : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
      simpa [one_div] using inv_anti₀ (by norm_num : 0 < (2 : ℝ)) hp
    simpa only [eulerFactor, div_eq_mul_inv, inv_pow] using
      local_bounds ha ha' (inv_pos.mpr hp0) hinv
  have hmajorant : Summable (fun p : Nat.Primes => 8 * (((p : ℕ) : ℝ)⁻¹) ^ 2) := by
    have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by decide)
    have hf : Summable (fun n : ℕ => 8 * ((n : ℝ)⁻¹) ^ 2) := by
      simpa only [inv_pow] using hs.mul_left 8
    exact hf.comp_injective (i := fun p : Nat.Primes => (p : ℕ)) Nat.Primes.coe_nat_injective
  have hs : Summable (fun p : Nat.Primes => eulerFactor a p - 1) :=
    Summable.of_nonneg_of_le (fun p => sub_nonneg.mpr (hlocal p).1.le)
      (fun p => (hlocal p).2) hmajorant
  have hprod : Multipliable (eulerFactor a) := by
    simpa [add_sub_cancel_left] using Real.multipliable_one_add_of_summable hs
  refine ⟨hprod, ?_⟩
  let two : Nat.Primes := ⟨2, Nat.prime_two⟩
  have htwo : eulerFactor a two ≤ ∏' p : Nat.Primes, eulerFactor a p := by
    have hlim : Filter.Tendsto (fun t : Finset Nat.Primes => ∏ p ∈ t, eulerFactor a p)
        Filter.atTop (nhds (∏' p : Nat.Primes, eulerFactor a p)) := hprod.hasProd
    apply ge_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop ({two} : Finset Nat.Primes)] with t ht
    simpa using Finset.prod_le_prod_of_subset_of_one_le (f := eulerFactor a) ht
      (fun p _ => zero_le_one.trans (hlocal p).1.le) (fun p _ _ => (hlocal p).1.le)
  have hp2 := (hlocal two).1.trans_le htwo
  have hgamma : 0 < (Real.Gamma ((2 : ℝ) ^ a))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (by positivity))
  simpa [divisorMomentConstant] using mul_lt_mul_of_pos_left hp2 hgamma

end OMA.P_mo_354503

theorem OMA.solution : type_of% @OMA.S_mo_354503.main := by
  exact OMA.P_mo_354503.bound
