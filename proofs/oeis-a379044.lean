import OMAStatements.S_oeis_a379044
import Mathlib

namespace OMA.P_oeis_a379044

open OMA.S_oeis_a379044

theorem power_of_two_of_greatestPrimeFactor_eq_two {m : ℕ}
    (hm : greatestPrimeFactor m = 2) : ∃ e : ℕ, 0 < e ∧ m = 2 ^ e := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [greatestPrimeFactor] at hm
  have unique_prime {p : ℕ} (hp : p.Prime) (hdvd : p ∣ m) : p = 2 := by
    have hle : p ≤ greatestPrimeFactor m :=
      Finset.le_sup (f := id) (hp.mem_primeFactors hdvd hm0)
    rw [hm] at hle
    exact le_antisymm hle hp.two_le
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hm0 unique_prime
  refine ⟨m.primeFactorsList.length, Nat.pos_of_ne_zero ?_, hpow⟩
  intro hzero
  have hm1 : m = 1 := by simpa only [hzero, pow_zero] using hpow
  simp [hm1, greatestPrimeFactor] at hm

theorem odd_successor_of_greatestPrimeFactor_eq_two (n : ℕ)
    (hn : greatestPrimeFactor (a (n + 2)) = 2) : Odd (a (n + 3)) := by
  change greatestPrimeFactor ((terms n).headD 0) = 2 at hn
  change Odd (sInf {m : ℕ | 0 < m ∧ m ∉ terms n ∧
    HasLeastPrimeNondivisor m (greatestPrimeFactor ((terms n).headD 0))})
  rw [hn]
  let candidates : Set ℕ := {m | 0 < m ∧ m ∉ terms n ∧ HasLeastPrimeNondivisor m 2}
  change Odd (sInf candidates)
  have hnonempty : candidates.Nonempty := by
    let bound := (terms n).toFinset.sup id
    let witness := 2 * bound + 1
    have hnovel : witness ∉ terms n := by
      intro hmem
      have hle : witness ≤ bound := Finset.le_sup (f := id) (List.mem_toFinset.mpr hmem)
      dsimp only [witness] at hle
      omega
    refine ⟨witness, by dsimp only [witness]; omega, hnovel, Nat.prime_two, ?_, ?_⟩
    · dsimp only [witness]
      omega
    · intro q hlt hprime
      exact (not_lt_of_ge hprime.two_le hlt).elim
  have hchosen : sInf candidates ∈ candidates := Nat.sInf_mem hnonempty
  exact Nat.not_even_iff_odd.mp fun heven => hchosen.2.2.2.1 (even_iff_two_dvd.mp heven)

/-- The terminal term is a power of two and the next greedy choice is odd. -/
theorem full_cycle_endpoint {start steps : ℕ} (hstart : 1 ≤ start)
    (hcycle : IsFullDecreasingCycle start steps) :
    (∃ e : ℕ, 0 < e ∧ a (start + steps) = 2 ^ e) ∧ Odd (a (start + steps + 1)) := by
  have hg : greatestPrimeFactor (a (start + steps)) = 2 := by
    simpa only [Nat.sub_self, Nat.nth_prime_zero_eq_two] using hcycle.2 steps le_rfl
  refine ⟨power_of_two_of_greatestPrimeFactor_eq_two hg, ?_⟩
  have hindex : start + steps = (start + steps - 2) + 2 := by
    have hsteps := hcycle.1
    omega
  rw [hindex] at hg ⊢
  exact odd_successor_of_greatestPrimeFactor_eq_two _ hg

end OMA.P_oeis_a379044

open OMA.S_oeis_a379044 OMA.P_oeis_a379044 in
theorem OMA.solution : type_of% @OMA.S_oeis_a379044.main := by
  intro start steps hstart hcycle
  exact (full_cycle_endpoint hstart hcycle).1
