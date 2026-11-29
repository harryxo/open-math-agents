import OMAStatements.S_oeis_a211175
import Mathlib

namespace OMA.P_oeis_a211175

open OMA.S_oeis_a211175

private theorem dvd_sq_add_one_iff (p k : ℕ) :
    p ∣ k ^ 2 + 1 ↔ (k : ZMod p) ^ 2 = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact ⟨eq_neg_of_add_eq_zero_left, fun h => by rw [h, neg_add_cancel]⟩

private theorem final_row {last : ℕ} (hlast : IsGreatest primeIndices last) :
    row last ⊤ = {p : ℕ | p = 2 ∨ p.Prime ∧ p % 4 = 1} := by
  ext p
  simp only [row, Set.mem_ofPred_eq, WithTop.natCast_lt_top, true_and]
  constructor
  · rintro ⟨hp, k, _, _, hdiv⟩
    let _ : Fact p.Prime := ⟨hp⟩
    have hmod := ZMod.mod_four_ne_three_of_sq_eq_neg_one ((dvd_sq_add_one_iff p k).1 hdiv)
    by_cases htwo : p = 2
    · exact Or.inl htwo
    · have hodd := hp.mod_two_eq_one_iff_ne_two.mpr htwo
      exact Or.inr ⟨hp, by omega⟩
  · intro h
    have hclass : p.Prime ∧ p % 4 ≠ 3 := by
      rcases h with htwo | ⟨hp, hp4⟩
      · subst p
        exact ⟨Nat.prime_two, by decide⟩
      · exact ⟨hp, by omega⟩
    obtain ⟨hp, hp4⟩ := hclass
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 hp4
    let k := r.val + p * (last + 1)
    have hk : last < k := by
      have hle := Nat.le_mul_of_pos_left (last + 1) hp.pos
      dsimp [k]
      omega
    have hcomposite : ¬ (k ^ 2 + 1).Prime := by
      intro hprime
      exact (not_le_of_gt hk) (hlast.2 (show k ∈ primeIndices from hprime))
    have hcast : (k : ZMod p) = r := by
      change ((r.val + p * (last + 1) : ℕ) : ZMod p) = r
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    refine ⟨hp, k, hk, hcomposite, (dvd_sq_add_one_iff p k).2 ?_⟩
    rw [hcast, pow_two]
    exact hr.symm

theorem exists_final_row (hf : primeIndices.Finite) :
    ∃ last, IsGreatest primeIndices last ∧
      row last ⊤ = {p : ℕ | p = 2 ∨ p.Prime ∧ p % 4 = 1} := by
  classical
  have hne : primeIndices.Nonempty := ⟨1, Nat.prime_two⟩
  have hlast : IsGreatest primeIndices (hf.toFinset.max' (hf.toFinset_nonempty.mpr hne)) := by
    simpa only [hf.coe_toFinset] using hf.toFinset.isGreatest_max' (hf.toFinset_nonempty.mpr hne)
  exact ⟨_, hlast, final_row hlast⟩

end OMA.P_oeis_a211175

theorem OMA.solution : type_of% @OMA.S_oeis_a211175.main := by
  exact OMA.P_oeis_a211175.exists_final_row
