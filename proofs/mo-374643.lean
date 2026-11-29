import OMAStatements.S_mo_374643
import Mathlib

namespace OMA.P_mo_374643

open OMA.S_mo_374643

private theorem weight_pos {r : ℕ} (hr : 0 < r) (c : Composition r) :
    0 < weight c := by
  have hlength : 0 < c.length := c.length_pos_of_pos hr
  unfold weight
  refine mul_pos (div_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hlength)) ?_
  apply List.prod_pos
  intro q hq
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
  exact div_pos one_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem support_card {r : ℕ} (hr : 0 < r) :
    (stieltjesPolynomial r).support.card = Fintype.card (Nat.Partition r) := by
  classical
  let embed : Nat.Partition r ↪ (ℕ →₀ ℕ) :=
    ⟨fun p => p.parts.toFinsupp, fun _ _ h => Nat.Partition.ext (Multiset.toFinsupp.injective h)⟩
  have hexp (c : Composition r) : embed (Nat.Partition.ofComposition r c) = exponents c := rfl
  have hsupport : (stieltjesPolynomial r).support = Finset.univ.map embed := by
    ext m
    rw [MvPolynomial.mem_support_iff, Finset.mem_map]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra! hnone
      apply h
      rw [stieltjesPolynomial, if_neg hr.ne', MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero
      intro c _
      have hne : exponents c ≠ m := hexp c ▸ hnone (Nat.Partition.ofComposition r c)
      rw [MvPolynomial.coeff_monomial, if_neg hne]
    · rintro ⟨p, rfl⟩
      obtain ⟨c, hc⟩ := Nat.Partition.ofComposition_surj p
      have hmatch : exponents c = embed p := by rw [← hexp c, hc]
      rw [stieltjesPolynomial, if_neg hr.ne', MvPolynomial.coeff_sum]
      apply ne_of_gt
      refine Finset.sum_pos' ?_ ⟨c, Finset.mem_univ _, ?_⟩
      · intro d _
        rw [MvPolynomial.coeff_monomial]
        split_ifs
        · exact (weight_pos hr d).le
        · exact le_rfl
      · rw [MvPolynomial.coeff_monomial, if_pos hmatch]
        exact weight_pos hr c
  rw [hsupport, Finset.card_map, Finset.card_univ]

end OMA.P_mo_374643

theorem OMA.solution : type_of% @OMA.S_mo_374643.main := by
  intro r
  cases r with
  | zero => simp [OMA.S_mo_374643.stieltjesPolynomial]
  | succ r => exact OMA.P_mo_374643.support_card (Nat.succ_pos r)
