import OMAStatements.S_oeis_a308643
import Mathlib

namespace OMA.P_oeis_a308643

open OMA.S_oeis_a308643

private theorem three_le_of_prime_odd {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  obtain ⟨j, hj⟩ := ho
  have := hp.two_le
  omega

private theorem third_cast {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (third p q : ℤ) = ((p : ℤ) - 1) * (q : ℤ) - p := by
  have hprod : 1 ≤ (p - 1) * (q - 1) :=
    Nat.mul_pos (by omega) (by omega)
  unfold third
  rw [Nat.cast_sub hprod, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_sub (by omega : 1 ≤ q)]
  push_cast
  ring

private theorem third_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) :
    p < third p q ∧ q < third p q := by
  have hp3 := three_le_of_prime_odd hp hop
  have hq3 := three_le_of_prime_odd hq hoq
  obtain ⟨x, hx⟩ := hop
  obtain ⟨y, hy⟩ := hoq
  have hlarge : 5 ≤ p ∨ 5 ≤ q := by omega
  unfold third
  rcases hlarge with h5 | h5
  · have h1 := Nat.mul_le_mul_left (p - 1) (show 2 ≤ q - 1 by omega)
    have h2 := Nat.mul_le_mul_right (q - 1) (show 4 ≤ p - 1 by omega)
    omega
  · have h1 := Nat.mul_le_mul_left (p - 1) (show 4 ≤ q - 1 by omega)
    have h2 := Nat.mul_le_mul_right (q - 1) (show 2 ≤ p - 1 by omega)
    omega

private theorem term_of_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) (hr : (third p q).Prime) :
    IsTerm (p * q * third p q) := by
  let r := third p q
  change r.Prime at hr
  change IsTerm (p * q * r)
  obtain ⟨hpr, hqr⟩ := third_gt hp hq hop hoq hne
  have hpr' : p ≠ r := hpr.ne
  have hqr' : q ≠ r := hqr.ne
  have hpqC := (Nat.coprime_primes hp hq).2 hne
  have hprC := (Nat.coprime_primes hp hr).2 hpr'
  have hqrC := (Nat.coprime_primes hq hr).2 hqr'
  have hC : (p * q).Coprime r := Nat.coprime_mul_iff_left.mpr ⟨hprC, hqrC⟩
  have hpq : 1 < p * q := hp.one_lt.trans_le
    (Nat.le_of_dvd (Nat.mul_pos hp.pos hq.pos) ⟨q, rfl⟩)
  have hpqr : 1 < p * q * r :=
    hpq.trans_le (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) ⟨r, rfl⟩)
  have hsf : Squarefree (p * q * r) := (Nat.squarefree_mul hC).2
    ⟨(Nat.squarefree_mul hpqC).2 ⟨hp.squarefree, hq.squarefree⟩, hr.squarefree⟩
  refine ⟨(hop.mul hoq).mul (hr.odd_of_ne_two (by have := hp.two_le; omega)), hsf,
    hpqr, Nat.not_prime_mul hpq.ne' hr.ne_one, ?_⟩
  have hset : (p * q * r).primeFactors = {p, q, r} := by
    rw [hC.primeFactors_mul, hpqC.primeFactors_mul, hp.primeFactors, hq.primeFactors,
      hr.primeFactors]
    ext i
    simp
  have hsum : p + q + r = p * q := by
    exact_mod_cast (show (p : ℤ) + q + (r : ℤ) = (p : ℤ) * q by
      dsimp [r]
      rw [third_cast (three_le_of_prime_odd hp hop) (three_le_of_prime_odd hq hoq)]
      ring)
  rw [hset]
  simp only [Finset.sum_insert (show p ∉ ({q, r} : Finset ℕ) by simp [hne, hpr']),
    Finset.sum_insert (show q ∉ ({r} : Finset ℕ) by simpa using hqr'),
    Finset.sum_singleton, ← Nat.add_assoc, hsum]
  exact ⟨r, rfl⟩

private theorem infinite_family (hD : Dickson) (p : ℕ) (hp : p.Prime) (hop : Odd p) :
    (family p).Infinite := by
  let a : Fin 2 → ℕ := ![1, p - 1]
  let b : Fin 2 → ℤ := ![0, -(p : ℤ)]
  have hp3 := three_le_of_prime_odd hp hop
  have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub (by omega)
  have hpos : ∀ i, 0 < a i := by
    intro i
    fin_cases i <;> simp [a] <;> omega
  have hadmissible : ∀ ℓ : ℕ, ℓ.Prime →
      ∃ x : ℕ, ∀ i, ¬ (ℓ : ℤ) ∣ (a i : ℤ) * (x : ℤ) + b i := by
    intro ℓ hℓ
    have hnot : ¬ (ℓ : ℤ) ∣ (1 : ℤ) := by
      exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) hℓ.one_lt)
    refine ⟨1, fun i => ?_⟩
    fin_cases i
    · simpa [a, b] using hnot
    · change ¬ (ℓ : ℤ) ∣ (a (1 : Fin 2) : ℤ) * (1 : ℕ) + b (1 : Fin 2)
      have he : (a (1 : Fin 2) : ℤ) * (1 : ℕ) + b (1 : Fin 2) = -1 := by
        simp [a, b, hcast]
        ring
      rw [he]
      simpa using hnot
  have hI := hD 2 a b hpos hadmissible
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨q, hq, hlarge⟩ := hI.exists_gt (max N p)
  have hqP : q.Prime := by simpa [a, b] using hq (0 : Fin 2)
  have hqp : p < q := lt_of_le_of_lt (le_max_right _ _) hlarge
  have hoq : Odd q := hqP.odd_of_ne_two (by omega)
  have hr' : ((((p : ℤ) - 1) * q - p).toNat).Prime := by
    simpa [a, b, hcast, sub_eq_add_neg] using hq (1 : Fin 2)
  have hr : (third p q).Prime := by
    rw [← third_cast hp3 (three_le_of_prime_odd hqP hoq)] at hr'
    simpa using hr'
  let k := p * q * third p q
  have hk : 0 < k := Nat.mul_pos (Nat.mul_pos hp.pos hqP.pos) hr.pos
  have hqk : q ≤ k := Nat.le_of_dvd hk ⟨p * third p q, by dsimp [k]; ring⟩
  exact ⟨k, ⟨q, hqP, hoq, hqp.ne, hr, rfl, term_of_primes hp hqP hop hoq hqp.ne hr⟩,
    (lt_of_le_of_lt (le_max_left _ _) hlarge).trans_le hqk⟩

end OMA.P_oeis_a308643

open OMA.P_oeis_a308643

theorem OMA.solution : type_of% @OMA.S_oeis_a308643.main := by
  exact ⟨fun _ _ => term_of_primes, infinite_family⟩
