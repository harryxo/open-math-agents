import OMAStatements.S_mo_112419
import Mathlib

namespace OMA.P_mo_112419

lemma summ (x : ℝ) (hx : |x| < 1) :
    Summable fun c : ℕ+ × ℕ+ => (Nat.totient (c.1 : ℕ) : ℝ) * x ^ ((c.1 : ℕ) * (c.2 : ℕ)) := by
  have h := (summable_prod_mul_pow (𝕜 := ℝ) 1 (r := x) (by simpa using hx)).prod_symm
  refine Summable.of_norm_bounded h.norm ?_
  intro p
  simp only [Prod.fst_swap, Prod.snd_swap, pow_one, norm_mul, norm_pow, Real.norm_eq_abs]
  rw [mul_comm (p.2 : ℕ) (p.1 : ℕ)]
  gcongr
  exact_mod_cast Nat.totient_le _

lemma geom (x : ℝ) (hx : |x| < 1) (d : ℕ+) :
    ∑' c : ℕ+, (Nat.totient (d : ℕ) : ℝ) * x ^ ((d : ℕ) * (c : ℕ)) =
      (Nat.totient (d : ℕ) : ℝ) * x ^ (d : ℕ) / (1 - x ^ (d : ℕ)) := by
  have hy : |x ^ (d : ℕ)| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hx d.ne_zero
  rw [tsum_mul_left, mul_div_assoc]
  congr 1
  rw [tsum_pnat_eq_tsum_succ (f := fun c => x ^ ((d : ℕ) * c))]
  simp_rw [pow_mul, pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_abs_lt_one hy, mul_comm, div_eq_mul_inv]

lemma fiber (x : ℝ) (n : ℕ+) :
    ∑' y : (n : ℕ).divisorsAntidiagonal,
      (fun c : ℕ+ × ℕ+ => (Nat.totient (c.1 : ℕ) : ℝ) * x ^ ((c.1 : ℕ) * (c.2 : ℕ)))
        (sigmaAntidiagonalEquivProd ⟨n, y⟩) = (n : ℝ) * x ^ (n : ℕ) := by
  rw [tsum_fintype, Finset.univ_eq_attach]
  simp only [sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, Equiv.coe_fn_mk, PNat.mk_coe]
  rw [Finset.sum_attach (n : ℕ).divisorsAntidiagonal
    (fun y : ℕ × ℕ => (Nat.totient y.1 : ℝ) * x ^ (y.1 * y.2))]
  have : ∀ y ∈ (n : ℕ).divisorsAntidiagonal,
      (Nat.totient y.1 : ℝ) * x ^ (y.1 * y.2) = (Nat.totient y.1 : ℝ) * x ^ (n : ℕ) := by
    intro y hy
    rw [(Nat.mem_divisorsAntidiagonal.mp hy).1]
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul,
    Nat.sum_divisorsAntidiagonal (fun a _ => (Nat.totient a : ℝ))]
  congr 1
  exact_mod_cast Nat.sum_totient (n : ℕ)

lemma lambert (x : ℝ) (hx : |x| < 1) :
    ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) = x / (1 - x) ^ 2 := by
  have hs := summ x hx
  rw [← tsum_congr (geom x hx), ← hs.tsum_prod]
  have hs' : Summable fun s : (n : ℕ+) × (n : ℕ).divisorsAntidiagonal =>
      (Nat.totient ((sigmaAntidiagonalEquivProd s).1 : ℕ) : ℝ) *
        x ^ (((sigmaAntidiagonalEquivProd s).1 : ℕ) * ((sigmaAntidiagonalEquivProd s).2 : ℕ)) :=
    (sigmaAntidiagonalEquivProd.summable_iff).mpr hs
  rw [← sigmaAntidiagonalEquivProd.tsum_eq, hs'.tsum_sigma]
  rw [tsum_congr (fiber x)]
  have h0 := tsum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := x) (by simpa using hx)
  rw [← h0, ← tsum_zero_pnat_eq_tsum_nat (f := fun n : ℕ => (n : ℝ) * x ^ n)]
  · simp
  · exact (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (by simpa using hx)).summable

end OMA.P_mo_112419

open OMA.P_mo_112419 in
theorem OMA.solution : type_of% @OMA.S_mo_112419.main := by
  refine ⟨lambert, ?_⟩
  have h := lambert (1 / 2) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have e : ∀ n : ℕ+, (Nat.totient n : ℝ) / (2 ^ (n : ℕ) - 1) =
      (Nat.totient n : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ) / (1 - (1 / 2 : ℝ) ^ (n : ℕ)) := by
    intro n
    have h2 : (1 : ℝ) < 2 ^ (n : ℕ) := one_lt_pow₀ (by norm_num) n.ne_zero
    have h3 : (2 : ℝ) ^ (n : ℕ) - 1 ≠ 0 := by linarith
    have h4 : (1 : ℝ) - (1 / 2) ^ (n : ℕ) ≠ 0 := by
      rw [one_div_pow]
      have : (1 : ℝ) / 2 ^ (n : ℕ) < 1 := by rw [div_lt_one (by positivity)]; exact h2
      linarith
    field_simp
    have k : ((1:ℝ)/2)^(n:ℕ) * 2^(n:ℕ) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-1 : ℝ) * k
  rw [tsum_congr e, h]
  norm_num
