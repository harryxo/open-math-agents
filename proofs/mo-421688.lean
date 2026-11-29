import OMAStatements.S_mo_421688
import Mathlib

open Polynomial OMA.S_mo_421688

namespace OMA.P_mo_421688

private theorem zero_factor_iff {ζ : ℂ} {m k : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : 2 ≤ m)
    (hk : k < m) : 1 + ζ ^ k = 0 ↔ 2 * k = m := by
  constructor
  · intro hzero
    have hz : ζ ^ k = -1 := by linear_combination hzero
    have hkpos : 0 < k := by
      by_contra! h
      have hk0 : k = 0 := by omega
      simp [hk0] at hzero
    have hpow : ζ ^ (2 * k) = 1 := by
      rw [Nat.mul_comm 2 k, pow_mul, hz]
      norm_num
    obtain ⟨q, hq⟩ := (hζ.pow_eq_one_iff_dvd (2 * k)).mp hpow
    by_cases hq1 : q = 1
    · simpa [hq1] using hq
    · have hq0 : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hq
        omega
      have hle := Nat.mul_le_mul_left m (show 2 ≤ q by omega)
      omega
  · intro hk2
    have hpow : (ζ ^ k) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm k 2, hk2, hζ.pow_eq_one]
    rcases sq_eq_one_iff.mp hpow with h | h
    · have hle := Nat.le_of_dvd (show 0 < k by omega) ((hζ.pow_eq_one_iff_dvd k).mp h)
      omega
    · simp [h]

private theorem split_power (z : ℂ) (a : ℤ) :
    z ^ a = z ^ a.toNat / z ^ (-a).toNat := by
  cases a <;> simp [zpow_negSucc]

private theorem eval_exponent_product (z : ℂ) (m : ℕ) (a : ℕ → ℤ) :
    Polynomial.aeval z (exponentProduct m a) =
      ∏ k ∈ Finset.range m, (1 + z ^ k) ^ (a k).toNat := by
  simp [exponentProduct, map_prod]

private theorem remainder_zero_iff (m : ℕ) (a : ℕ → ℤ) (hm : 0 < m) :
    relationRemainder m a = 0 ↔
      ∀ j : ℕ, j < m.totient → (relationRemainder m a).coeff j = 0 := by
  have hdegree : (cyclotomic m ℤ).natDegree = m.totient :=
    natDegree_cyclotomic m ℤ
  have hne : cyclotomic m ℤ ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hdegree
    exact (Nat.totient_pos.mpr hm).ne' hdegree.symm
  have hremainder : (relationRemainder m a).natDegree < m.totient := by
    rw [← hdegree]
    exact natDegree_modByMonic_lt _ (cyclotomic.monic m ℤ) hne
  constructor
  · intro h j _
    simp [h]
  · intro h
    apply Polynomial.ext
    intro j
    rw [coeff_zero]
    by_cases hj : j < m.totient
    · exact h j hj
    · exact coeff_eq_zero_of_natDegree_lt (hremainder.trans_le (Nat.le_of_not_gt hj))

end OMA.P_mo_421688

open OMA.P_mo_421688

theorem OMA.solution : type_of% @OMA.S_mo_421688.main := by
  intro m a hm _
  dsimp only
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / m)
  have hmpos : 0 < m := by omega
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hmpos.ne'
  have hΦ := cyclotomic_eq_minpoly hζ hmpos
  let poly : Polynomial ℤ := exponentProduct m a - exponentProduct m (fun k => -a k)
  have hremainder : Polynomial.aeval ζ poly = 0 ↔
      ∀ j : ℕ, j < m.totient → (relationRemainder m a).coeff j = 0 := by
    rw [← remainder_zero_iff m a hmpos]
    change Polynomial.aeval ζ poly = 0 ↔ poly %ₘ cyclotomic m ℤ = 0
    rw [modByMonic_eq_zero_iff_dvd (cyclotomic.monic m ℤ), hΦ]
    exact minpoly.isIntegrallyClosed_dvd_iff (hζ.isIntegral hmpos) poly
  have heval (hguard : ∀ k : ℕ, k < m → 2 * k = m → a k = 0) :
      (∏ k ∈ Finset.range m, (1 + ζ ^ k) ^ a k) = 1 ↔ Polynomial.aeval ζ poly = 0 := by
    have hden : (∏ k ∈ Finset.range m, (1 + ζ ^ k) ^ (-a k).toNat) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      by_cases hbase : 1 + ζ ^ k = 0
      · have hklt := Finset.mem_range.mp hk
        have ha := hguard k hklt ((zero_factor_iff hζ hm hklt).mp hbase)
        simp [ha]
      · exact pow_ne_zero _ hbase
    rw [Finset.prod_congr rfl (fun k _ => split_power (1 + ζ ^ k) (a k)),
      Finset.prod_div_distrib, div_eq_iff hden]
    simp [poly, eval_exponent_product, sub_eq_zero]
  change (∏ k ∈ Finset.range m, (1 + ζ ^ k) ^ a k) = 1 ↔ _
  constructor
  · intro hproduct
    have hne : (∏ k ∈ Finset.range m, (1 + ζ ^ k) ^ a k) ≠ 0 := by
      rw [hproduct]
      exact one_ne_zero
    have hguard (k : ℕ) (hk : k < m) (hk2 : 2 * k = m) : a k = 0 := by
      by_contra ha
      have hfactor := Finset.prod_ne_zero_iff.mp hne k (Finset.mem_range.mpr hk)
      exact hfactor ((zpow_eq_zero_iff ha).mpr ((zero_factor_iff hζ hm hk).mpr hk2))
    exact ⟨hguard, hremainder.mp ((heval hguard).mp hproduct)⟩
  · rintro ⟨hguard, hcoeff⟩
    exact (heval hguard).mpr (hremainder.mpr hcoeff)
