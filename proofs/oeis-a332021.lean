import OMAStatements.S_oeis_a332021
import Mathlib

namespace OMA.P_oeis_a332021

open OMA.S_oeis_a332021

private theorem class_ne_zero {m : ℕ} (hm : 0 < m) : (m : ZMod (primeAt m)) ≠ 0 := by
  have hlt : m < primeAt m := by
    unfold primeAt
    have h := Nat.add_two_le_nth_prime (m - 1)
    omega
  intro hzero
  exact Nat.not_dvd_of_pos_of_lt hm hlt ((ZMod.natCast_eq_zero_iff m (primeAt m)).mp hzero)

private theorem count_add (x : ℝ) : residueCount x + nonresidueCount x = ⌊x⌋₊ := by
  classical
  unfold residueCount nonresidueCount
  have hfilter : (Finset.Icc 1 ⌊x⌋₊).filter nonresidue =
      (Finset.Icc 1 ⌊x⌋₊).filter (fun m => ¬ residue m) := by
    apply Finset.filter_congr
    intro m hm
    have hpos : 0 < m := (Finset.mem_Icc.mp hm).1
    exact ⟨fun h => h.2, fun h => ⟨class_ne_zero hpos, h⟩⟩
  rw [hfilter, Finset.card_filter_add_card_filter_not]
  simp

end OMA.P_oeis_a332021

open OMA.S_oeis_a332021 in
theorem OMA.solution : type_of% @OMA.S_oeis_a332021.main := by
  intro h
  have hfloor : Filter.Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) Filter.atTop (nhds 1) :=
    tendsto_nat_floor_div_atTop
  have hdiff := hfloor.sub h
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hdiff
  refine hdiff.congr' (Filter.Eventually.of_forall ?_)
  intro x
  have hsum : (residueCount x : ℝ) + (nonresidueCount x : ℝ) = (⌊x⌋₊ : ℝ) := by
    exact_mod_cast OMA.P_oeis_a332021.count_add x
  rw [← sub_div]
  congr 1
  linarith
