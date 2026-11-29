import OMAStatements.S_mo_359679
import Mathlib

open OMA.S_mo_359679

theorem OMA.solution : type_of% @OMA.S_mo_359679.main := by
  classical
  intro p hp hinj
  letI : Fact (1 < p) := ⟨hp.one_lt⟩
  have hp0 : (p : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : 1 < (p : ℚ≥0) := by exact_mod_cast hp.one_lt
  have hpos : 0 < ((p - 1 : ℕ) : ℚ≥0) := by
    exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
  have hroot : rootMonomial p 1 ^ p = rootMonomial p 0 := by
    simp only [rootMonomial, AddMonoidAlgebra.single_pow, one_pow]
    congr 1
    apply Subtype.ext
    change p • ((1 : ℚ≥0) / (p : ℚ≥0) ^ 1) = (1 : ℚ≥0) / (p : ℚ≥0) ^ 0
    simp [nsmul_eq_mul, one_div, hp0]
  let u := rootMonomial p 1 ^ (p - 1)
  let I := quotientIdeal p
  let y := Ideal.Quotient.mk I u
  have hyPow : y ^ p = 0 := by
    have hpower : u ^ p = rootMonomial p 0 ^ (p - 1) := by
      dsimp only [u]
      rw [← pow_mul, Nat.mul_comm (p - 1) p, pow_mul, hroot]
    change (Ideal.Quotient.mk I u) ^ p = 0
    rw [← map_pow, hpower]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hyNe : y ≠ 0 := by
    intro hy
    have hmem : u ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hy
    change u ∈ Ideal.span {rootMonomial p 0 ^ (p - 1)} at hmem
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem
    let v : exponents p := (p - 1) • rootExponent p 1
    let g : exponents p := (p - 1) • rootExponent p 0
    have hlt : v.1 < g.1 := by
      have hfrac : (1 : ℚ≥0) / (p : ℚ≥0) < 1 := by
        apply (div_lt_iff₀ (zero_lt_one.trans hp1)).mpr
        simpa only [one_mul] using hp1
      change (p - 1) • ((1 : ℚ≥0) / (p : ℚ≥0) ^ 1) <
        (p - 1) • ((1 : ℚ≥0) / (p : ℚ≥0) ^ 0)
      simp only [nsmul_eq_mul, pow_one, pow_zero, div_one]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hfrac hpos
    have hnot (k : exponents p) : g + k ≠ v := by
      intro h
      have h' : g.1 + k.1 = v.1 := congrArg Subtype.val h
      apply not_le_of_gt hlt
      rw [← h']
      exact le_add_of_nonneg_right (zero_le : 0 ≤ k.1)
    simp only [u, rootMonomial, AddMonoidAlgebra.single_pow, one_pow] at hw
    have hc := congrArg (fun a : RootPolynomialRing p ↦ a.coeff v) hw
    change (AddMonoidAlgebra.single v (1 : ZMod p)).coeff v =
      (AddMonoidAlgebra.single g (1 : ZMod p) * w).coeff v at hc
    rw [AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _ hnot] at hc
    exact one_ne_zero (by simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] using hc)
  exact hyNe (hinj (hyPow.trans (zero_pow hp.ne_zero).symm))
