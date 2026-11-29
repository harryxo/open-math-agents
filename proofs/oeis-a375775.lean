import OMAStatements.S_oeis_a375775
import Mathlib

namespace OMA.P_oeis_a375775

open OMA.S_oeis_a375775

private theorem no_fixed_prime_divisor (q : ℕ) (hq : q.Prime) :
    ∃ x : ℕ, ∀ i : ℕ, ¬ q ∣ x + i * (i + 1) := by
  by_cases hq2 : q = 2
  · subst q
    refine ⟨1, fun i hd => Nat.prime_two.not_dvd_one ?_⟩
    exact (Nat.dvd_add_iff_left (Nat.two_dvd_mul_add_one i)).mpr hd
  · have : Fact q.Prime := ⟨hq⟩
    obtain ⟨w, hw⟩ := FiniteField.exists_nonsquare
      (F := ZMod q) (by rwa [ZMod.ringChar_zmod_n])
    have h2 : (2 : ZMod q) ≠ 0 := by
      intro hz
      have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact hz)
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
    have h4 : (4 : ZMod q) ≠ 0 := by
      simpa only [show (4 : ZMod q) = 2 * 2 by ring] using mul_ne_zero h2 h2
    let x : ZMod q := (1 - w) / 4
    have hx : 4 * x = 1 - w := by
      dsimp [x]
      field_simp
    refine ⟨x.val, fun i hd => hw ?_⟩
    have hz : x + (i : ZMod q) * ((i : ZMod q) + 1) = 0 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val] using
        (ZMod.natCast_eq_zero_iff _ q).mpr hd
    refine ⟨2 * (i : ZMod q) + 1, ?_⟩
    linear_combination hx - 4 * hz

end OMA.P_oeis_a375775

theorem OMA.solution : type_of% @OMA.S_oeis_a375775.main := by
  intro dickson K
  let offset (i : Fin (K + 2)) : ℤ := ((i : ℕ) * ((i : ℕ) + 1) : ℕ)
  have hlocal (q : ℕ) (hq : q.Prime) :
      ∃ x : ℤ, ∀ i : Fin (K + 2), ¬ (q : ℤ) ∣ 1 * x + offset i := by
    obtain ⟨x, hx⟩ := OMA.P_oeis_a375775.no_fixed_prime_divisor q hq
    refine ⟨(x : ℤ), fun i => ?_⟩
    simpa only [one_mul, offset, ← Int.natCast_add, Int.natCast_dvd_natCast] using hx (i : ℕ)
  obtain ⟨p, _, hp⟩ := dickson (K + 2) (fun _ => 1) offset (by omega)
    (fun _ => by norm_num) hlocal 0
  have hprime (i : ℕ) (hi : i < K + 2) : (p + i * (i + 1)).Prime := by
    simpa only [one_mul, offset, ← Int.natCast_add, Int.toNat_natCast] using hp ⟨i, hi⟩
  exact ⟨p, by simpa using hprime 0 (by omega), by simpa using hprime 1 (by omega),
    fun i _ hi => hprime i (by omega)⟩
