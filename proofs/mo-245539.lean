import OMAStatements.S_mo_245539
import Mathlib

open scoped BigOperators
open OMA.S_mo_245539

theorem OMA.solution : type_of% @OMA.S_mo_245539.main := by
  intro P Q ℓ f g weights hP hQ hDiv hPrime _ _ hShift hPos hWeight
  constructor
  · apply Finset.sum_le_sum
    intro d hd
    by_cases hOne : ℓ d = 1
    · have hEmpty : d.primeFactors = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        have hq' : ℓ q ∈ (ℓ d).primeFactors := (hPrime d hd).mapsTo hq
        simp [hOne] at hq'
      simp [hEmpty]
    · have hImage : ℓ d ∈ P.divisors := hDiv.mapsTo hd
      have hMobius := congrArg (fun a : ArithmeticFunction ℝ => a (ℓ d))
        (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
      have hSum : (∑ n ∈ (ℓ d).divisors, (ArithmeticFunction.moebius n : ℝ)) = 0 := by
        simpa only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.intCoe_apply,
          ArithmeticFunction.one_apply_ne hOne] using hMobius
      have hNumerator : divisorWeight weights (ℓ d) ≤ 0 :=
        (hWeight (ℓ d) hImage).trans_eq hSum
      have hFactorPos (q : ℕ) (hq : q ∈ d.primeFactors) : 0 < g (ℓ q) - 1 := by
        have hq' : ℓ q ∈ (ℓ d).primeFactors := (hPrime d hd).mapsTo hq
        exact sub_pos.mpr (hPos (ℓ q)
          (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hImage) hP.ne_zero hq'))
      have hDenPos : 0 < ∏ q ∈ d.primeFactors, (g (ℓ q) - 1) :=
        Finset.prod_pos hFactorPos
      have hDenLe : (∏ q ∈ d.primeFactors, (g (ℓ q) - 1)) ≤
          ∏ q ∈ d.primeFactors, (f q - 1) := by
        apply Finset.prod_le_prod (fun q hq => (hFactorPos q hq).le)
        intro q hq
        have hqDiv : q ∈ Q.divisors := Nat.mem_divisors.mpr
          ⟨(Nat.dvd_of_mem_primeFactors hq).trans (Nat.dvd_of_mem_divisors hd), hQ.ne_zero⟩
        exact sub_le_sub_right (hShift q hqDiv) 1
      simpa only [neg_div, neg_le_neg_iff] using
        div_le_div_of_nonneg_left (neg_nonneg.mpr hNumerator) hDenPos hDenLe
  · refine Finset.sum_nbij ℓ (fun _ hd => hDiv.mapsTo hd) hDiv.injOn hDiv.surjOn ?_
    intro d hd
    have h := hPrime d hd
    have hProduct : (∏ q ∈ d.primeFactors, (g (ℓ q) - 1)) =
        ∏ p ∈ (ℓ d).primeFactors, (g p - 1) :=
      Finset.prod_nbij ℓ (fun _ hq => h.mapsTo hq) h.injOn h.surjOn (fun _ _ => rfl)
    rw [hProduct]
