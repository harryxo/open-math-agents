import OMAStatements.S_mo_359065
import Mathlib

-- Credit: harryxo

namespace OMA.P_mo_359065

open Filter Polynomial OMA.S_mo_359065
open scoped Topology

private noncomputable def scaledWeight (n k : ℕ) : ℝ[X] :=
  C ((n.choose k : ℝ) * (n.descFactorial k : ℝ) * (n : ℝ) ^ (n - k)) *
    (1 - X) ^ k * X ^ (2 * (n - k))

private noncomputable def discrepancy (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), (C (k : ℝ) - C (n : ℝ) + C (n : ℝ) * X) * scaledWeight n k

-- Terms with k < n have no linear coefficient. The last term contributes n times n factorial.
private theorem discrepancy_ne_zero {n : ℕ} (hn : 0 < n) : discrepancy n ≠ 0 := by
  have hsum :
      (∑ k ∈ Finset.range n,
        (C (k : ℝ) - C (n : ℝ) + C (n : ℝ) * X) * scaledWeight n k).coeff 1 = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [scaledWeight, ← mul_assoc, coeff_mul_X_pow', if_neg (by omega)]
  have hlast : ((C (n : ℝ) - C (n : ℝ) + C (n : ℝ) * X) *
      scaledWeight n n).coeff 1 = (n : ℝ) * (n.factorial : ℝ) := by
    have hterm : (C (n : ℝ) - C (n : ℝ) + C (n : ℝ) * X) * scaledWeight n n =
        (C (n : ℝ) * scaledWeight n n) * X := by
      simp only [sub_self, zero_add, mul_assoc]
      rw [mul_comm X (scaledWeight n n)]
    rw [hterm, show 1 = 0 + 1 by rfl, coeff_mul_X, coeff_zero_eq_eval_zero]
    simp [scaledWeight, Nat.descFactorial_self]
  intro hz
  have hc := congrArg (fun p : ℝ[X] => p.coeff 1) hz
  simp only [discrepancy, Finset.sum_range_succ, coeff_add, hsum, hlast, zero_add,
    coeff_zero] at hc
  have hp : 0 < (n : ℝ) * (n.factorial : ℝ) := by positivity
  exact hp.ne' hc

private theorem exists_avoiding_roots :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ, 0 < n → (discrepancy n).eval q ≠ 0 := by
  let roots : Set ℝ := ⋃ n : ℕ, {x | (discrepancy (n + 1)).IsRoot x}
  have hcount : roots.Countable := Set.countable_iUnion fun n =>
    (Polynomial.finite_setOfPred_isRoot (discrepancy_ne_zero (Nat.succ_pos n))).countable
  have hnsub : ¬ (Set.Ioo (0 : ℝ) 1 ⊆ roots) := by
    intro h
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (Cardinal.Real.Ioo_countable_iff.mp (hcount.mono h))
  obtain ⟨q, hq, hqr⟩ := Set.not_subset.mp hnsub
  refine ⟨q, hq.1, hq.2, fun n hn he => hqr ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    exact Set.mem_iUnion.mpr ⟨n, he⟩

private theorem eval_scaledWeight {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : k ≤ n) :
    (scaledWeight n k).eval q = q ^ n * weight n n k q 0 := by
  simp only [scaledWeight, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X,
    weight, if_pos hk, add_zero, div_pow, mul_pow, two_mul, pow_add]
  rw [show q ^ n = q ^ k * q ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hk]]
  field_simp [hq.ne']

private theorem eval_discrepancy {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {n : ℕ} (hn : 0 < n) (hm : mean n n q 0 / (n : ℝ) = 1 - q) :
    (discrepancy n).eval q = 0 := by
  let D := ∑ k ∈ Finset.range (n + 1), weight n n k q 0
  let N := ∑ k ∈ Finset.range (n + 1), (k : ℝ) * weight n n k q 0
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : N / D = (n : ℝ) * (1 - q) := by
    have h := (div_eq_iff hnR).mp hm
    simpa only [mean, N, D, mul_comm] using h
  have hd : D ≠ 0 := by
    intro h
    rw [h, div_zero] at he
    exact (mul_pos (by positivity : 0 < (n : ℝ)) (sub_pos.mpr hq₁)).ne' he.symm
  have hN : N = (n : ℝ) * (1 - q) * D := (div_eq_iff hd).mp he
  simp only [discrepancy, Polynomial.eval_finsetSum, eval_mul, eval_add, eval_sub,
    eval_C, eval_X]
  calc
    _ = ∑ k ∈ Finset.range (n + 1),
        q ^ n * ((k : ℝ) * weight n n k q 0 -
          ((n : ℝ) * (1 - q)) * weight n n k q 0) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [eval_scaledWeight hq (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      ring
    _ = q ^ n * (N - (n : ℝ) * (1 - q) * D) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 0 := by rw [hN, sub_self, mul_zero]

private theorem fails :
    ¬ (∀ (q : ℝ), 0 < q → q < 1 → ∀ (ε : ℕ → ℝ) (m : ℕ → ℕ),
      (∀ n, 0 ≤ q + ε n) → Tendsto ε atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 1) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
        |mean n (m n) q (ε n) / n - (1-q)| ≤
          C * (|(m n : ℝ)/n - 1| + |ε n|)) := by
  intro h
  obtain ⟨q, hq, hq₁, havoid⟩ := exists_avoiding_roots
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (div_self (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)).symm
  obtain ⟨K, -, hK⟩ :=
    h q hq hq₁ (fun _ => 0) id (fun _ => by simpa using hq.le) tendsto_const_nhds hlim
  obtain ⟨B, hB⟩ := eventually_atTop.mp hK
  let n := B + 1
  have hn : 0 < n := Nat.succ_pos _
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hbound := hB n (by omega)
  simp only [id_eq, div_self hnR, sub_self, abs_zero, add_zero, mul_zero] at hbound
  have he : mean n n q 0 / (n : ℝ) = 1 - q := by
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _)))
  exact havoid n hn (eval_discrepancy hq hq₁ hn he)

end OMA.P_mo_359065

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359065.main) := by
  exact OMA.P_mo_359065.fails
