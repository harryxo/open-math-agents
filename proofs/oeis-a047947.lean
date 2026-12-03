import OMAStatements.S_oeis_a047947
import Mathlib

namespace OMA.P_oeis_a047947

open OMA.S_oeis_a047947

/-- A progression of length m with step m! omits a residue class at every prime. -/
private theorem width_lower_bound (m k : ℕ) (hm : 0 < m) (hk : m * m.factorial ≤ k) :
    m ≤ widthMaximum k := by
  classical
  let step : ℕ := m.factorial
  have hstep : 0 < step := Nat.factorial_pos m
  let scale : ℕ ↪ ℕ :=
    ⟨fun i => i * step, fun _ _ h => mul_right_cancel₀ hstep.ne' h⟩
  let offsets := (Finset.range m).map scale
  have hcard : offsets.card = m := by
    simp [offsets]
  have hzero : 0 ∈ offsets := by
    exact Finset.mem_map.mpr ⟨0, Finset.mem_range.mpr hm, zero_mul step⟩
  have hsubset : offsets ⊆ Finset.range k := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr ((Nat.mul_lt_mul_of_pos_right hi' hstep).trans_le hk)
  have hadm : IsAdmissible offsets := by
    intro p hp
    by_cases hpm : p ≤ m
    · have hdvd : p ∣ step := Nat.dvd_factorial hp.pos hpm
      refine ⟨1, hp.one_lt, ?_⟩
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
      change (i * step) % p ≠ 1
      rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd i)]
      decide
    · have hsmall : (offsets.image (fun a => a % p)).card < (Finset.range p).card := by
        rw [Finset.card_range]
        exact Finset.card_image_le.trans_lt (by omega)
      obtain ⟨r, hr, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
      exact ⟨r, Finset.mem_range.mp hr,
        fun a ha h => hmiss (Finset.mem_image.mpr ⟨a, ha, h⟩)⟩
  have hmem : offsets ∈ (Finset.range k).powerset.filter
      (fun s => 0 ∈ s ∧ IsAdmissible s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubset, hzero, hadm⟩
  rw [← hcard]
  exact Finset.le_sup hmem

private theorem finite_widths (n : ℕ) : (widthsWithMaximum n).Finite := by
  apply (Set.finite_lt_nat ((n + 1) * (n + 1).factorial)).subset
  intro k hk
  change 0 < k ∧ widthMaximum k = n at hk
  change k < (n + 1) * (n + 1).factorial
  by_contra! h
  have hlower := width_lower_bound (n + 1) k (Nat.succ_pos n) h
  omega

end OMA.P_oeis_a047947

open OMA.S_oeis_a047947 OMA.P_oeis_a047947 in
theorem OMA.solution : type_of% @OMA.S_oeis_a047947.main := by
  refine ⟨fun n => (widthsWithMaximum n.1).ncard, ?_, ?_⟩
  · intro n
    exact ⟨finite_widths n.1, Set.ncard_eq_toFinset_card _ (finite_widths n.1)⟩
  · intro f hf
    funext n
    obtain ⟨h, heq⟩ := hf n
    exact heq.trans (Set.ncard_eq_toFinset_card _ h).symm
