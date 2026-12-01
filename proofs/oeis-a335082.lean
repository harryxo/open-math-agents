import OMAStatements.S_oeis_a335082
import Mathlib

namespace OMA.P_oeis_a335082

open OMA.S_oeis_a335082

private theorem modEq_prime_powers {N a b : ℕ} (hN : N ≠ 0)
    (h : ∀ p ∈ N.primeFactors, a ≡ b [MOD p ^ N.factorization p]) :
    a ≡ b [MOD N] := by
  classical
  have combine (s : Finset ℕ) (hs : s ⊆ N.primeFactors) :
      a ≡ b [MOD ∏ p ∈ s, p ^ N.factorization p] := by
    induction s using Finset.induction_on with
    | empty => simpa using (Nat.modEq_one : a ≡ b [MOD 1])
    | @insert p s hp ih =>
      have hps : p ∈ N.primeFactors := hs (Finset.mem_insert_self _ _)
      have hss : s ⊆ N.primeFactors := fun q hq => hs (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime (p ^ N.factorization p) (∏ q ∈ s, q ^ N.factorization q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        have hne : p ≠ q := fun he => hp (he ▸ hq)
        exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hps).1
          (Nat.mem_primeFactors.mp (hss hq)).1).2 hne).pow _ _
      rw [Finset.prod_insert hp, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
      exact ⟨h _ hps, ih hss⟩
  have hprod : (∏ p ∈ N.primeFactors, p ^ N.factorization p) = N := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hN]
  rw [← hprod]
  exact combine N.primeFactors (fun _ hmem => hmem)

private theorem basis_image {N : ℕ} (hN : N ≠ 0) {e : ℕ → ℕ}
    (hlt : ∀ p ∈ N.primeFactors, e p < N)
    (hcoord : ∀ p ∈ N.primeFactors, ∀ q ∈ N.primeFactors,
      e p ≡ (if q = p then 1 else 0) [MOD q ^ N.factorization q]) :
    basis N = N.primeFactors.image e := by
  ext x
  simp only [basis, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hx, p, hp, hxp⟩
    have heq := modEq_prime_powers hN fun q hq => (hcoord p hp q hq).trans (hxp q hq).symm
    exact ⟨p, hp, heq.eq_of_lt_of_lt (hlt p hp) hx⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hlt p hp, p, hp, hcoord p hp⟩

private theorem exists_small_coprime {m q p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hq : m * (4 * m + 4) ≤ q) :
    ∃ t : ℕ, ¬ p ∣ t ∧ m * t < q ∧ q < (m + 1) * t := by
  let d := q / m
  have hd : 4 * m + 4 ≤ d := (Nat.le_div_iff_mul_le hm).2 (by simpa [mul_comm] using hq)
  let t := if p ∣ d - 1 then d - 2 else d - 1
  have htd : d - 2 ≤ t ∧ t < d := by
    dsimp [t]
    split <;> omega
  have hpnd : ¬ p ∣ t := by
    dsimp [t]
    split
    · rename_i h
      intro h'
      have : p ∣ (d - 1) - (d - 2) := Nat.dvd_sub h h'
      rw [show d - 1 - (d - 2) = 1 by omega] at this
      exact hp.not_dvd_one this
    · assumption
  refine ⟨t, hpnd, ?_, ?_⟩
  · exact (Nat.mul_lt_mul_of_pos_left htd.2 hm).trans_le (Nat.mul_div_le q m)
  · have hsum : q % m + m * d = q := Nat.mod_add_div q m
    have hrem := Nat.mod_lt q hm
    have hdle : d ≤ t + 2 := by omega
    have hmul := Nat.mul_le_mul_left m hdle
    have hlt : 3 * m < t := by omega
    calc
      q < m * (t + 3) := by nlinarith
      _ < (m + 1) * t := by nlinarith

private theorem primeFactors_prod_powers (S : Finset ℕ) {E : ℕ} (hE : E ≠ 0)
    (hp : ∀ p ∈ S, p.Prime) : (∏ p ∈ S, p ^ E).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hnot ih =>
    have hpp := hp p (Finset.mem_insert_self _ _)
    have hs : ∀ q ∈ S, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hpos : 0 < ∏ q ∈ S, q ^ E := Finset.prod_pos fun q hq => pow_pos (hs q hq).pos _
    rw [Finset.prod_insert hnot, Nat.primeFactors_mul (pow_ne_zero _ hpp.ne_zero) hpos.ne',
      Nat.primeFactors_prime_pow hE hpp, ih hs, Finset.singleton_union]

private theorem exists_prime_inverse {U Q : ℕ} (hQ : Q ≠ 0) (hcop : U.Coprime Q) (b : ℕ) :
    ∃ r > b, r.Prime ∧ U * r ≡ 1 [MOD Q] := by
  have : NeZero Q := ⟨hQ⟩
  let u := ZMod.unitOfCoprime U hcop
  obtain ⟨r, hgt, hr, hru⟩ := Nat.forall_exists_prime_gt_and_eq_mod (u⁻¹).isUnit b
  refine ⟨r, hgt, hr, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, hru]
  exact u.mul_inv


private theorem chain (n : ℕ) (hn : 0 < n) :
    ∃ N : ℕ, 0 < N ∧ ∀ k ∈ Finset.Icc 1 n,
      k ∣ N ∧ 2 ≤ (N / k).primeFactors.card ∧ basis (N / k) = basis N ∧
        (∑ e ∈ basis (N / k), e) = k * (N / k) + 1 := by
  classical
  let T := (Finset.range n).image (Nat.nth Nat.Prime)
  let S := T ∪ n.factorial.primeFactors
  let m := S.card
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    · exact (Nat.mem_primeFactors.mp hp).1
  have hnm : n ≤ m := by
    have hcard : T.card = n := by
      simp [T, Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime)]
    rw [← hcard]
    exact Finset.card_le_card Finset.subset_union_left
  have hm : 0 < m := hn.trans_le hnm
  have hSne : S.Nonempty := Finset.card_pos.mp hm
  let E := (m + 1) * (4 * m + 4)
  have hE : 0 < E := by dsimp [E]; positivity
  let B := ∏ p ∈ S, p ^ E
  have hB : 0 < B := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
  have hBS : B.primeFactors = S := primeFactors_prod_powers S hE.ne' hS
  let Q := n.factorial * B
  have hQ : 0 < Q := Nat.mul_pos (Nat.factorial_pos _) hB
  have hQS : Q.primeFactors = S := by
    rw [show Q = n.factorial * B by rfl,
      Nat.primeFactors_mul (Nat.factorial_ne_zero _) hB.ne', hBS]
    exact Finset.union_eq_right.mpr Finset.subset_union_right
  let q (p : ℕ) := p ^ Q.factorization p
  let C (p : ℕ) := ∏ v ∈ S.erase p, q v
  have hprod : (∏ p ∈ S, q p) = Q := by
    change (∏ p ∈ S, p ^ Q.factorization p) = Q
    rw [← hQS, ← Nat.prod_factorization_eq_prod_primeFactors,
      Nat.prod_factorization_pow_eq_self hQ.ne']
  have hC : ∀ p ∈ S, q p * C p = Q := by
    intro p hp
    exact (Finset.mul_prod_erase S q hp).trans hprod
  have hlarge : ∀ p ∈ S, m * (4 * m + 4) ≤ q p := by
    intro p hp
    have hd : p ^ E ∣ Q := (Finset.dvd_prod_of_mem (fun v => v ^ E) hp).trans (dvd_mul_left B _)
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (hS p hp).ne_zero)
      hQ.ne').2 hd p
    rw [Nat.factorization_pow_self (hS p hp)] at hle
    calc
      m * (4 * m + 4) ≤ E := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ p ^ E := (Nat.lt_pow_self (hS p hp).one_lt).le
      _ ≤ q p := Nat.pow_le_pow_right (hS p hp).pos hle
  have htExists : ∀ p : ℕ, ∃ t : ℕ, p ∈ S → ¬ p ∣ t ∧ m * t < q p ∧ q p < (m + 1) * t := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨t, ht⟩ := exists_small_coprime hm (hS p hp) (hlarge p hp)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose t ht using htExists
  let U := ∑ p ∈ S, t p * C p
  have hCpos : ∀ p : ℕ, 0 < C p := by
    intro p
    exact Finset.prod_pos fun v hv => pow_pos (hS v (Finset.mem_of_mem_erase hv)).pos _
  have hupper : m * U < m * Q := by
    rw [show m * Q = ∑ _ ∈ S, Q by simp [m], show m * U = ∑ p ∈ S, m * (t p * C p) by
      simp [U, Finset.mul_sum]]
    apply Finset.sum_lt_sum_of_nonempty hSne
    intro p hp
    rw [← mul_assoc, ← hC p hp]
    exact Nat.mul_lt_mul_of_pos_right (ht p hp).2.1 (hCpos p)
  have hU : U < Q := lt_of_not_ge fun hge => (not_le_of_gt hupper) (Nat.mul_le_mul_left _ hge)
  have hlower : m * Q < (m + 1) * U := by
    rw [show m * Q = ∑ _ ∈ S, Q by simp [m],
      show (m + 1) * U = ∑ p ∈ S, (m + 1) * (t p * C p) by simp [U, Finset.mul_sum]]
    apply Finset.sum_lt_sum_of_nonempty hSne
    intro p hp
    rw [← mul_assoc, ← hC p hp]
    exact Nat.mul_lt_mul_of_pos_right (ht p hp).2.2 (hCpos p)
  have hdivC : ∀ p ∈ S, ∀ v : ℕ, p ≠ v → q p ∣ C v := by
    intro p hp v hne
    exact Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr ⟨hne, hp⟩)
  have hmodU : ∀ p ∈ S, U ≡ t p * C p [MOD q p] := by
    intro p hp
    apply Nat.sum_modEq_single (fun hn => (hn hp).elim)
    intro v hv hne
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (hdivC p hp v hne.symm) _)
  have hcop : U.Coprime Q := by
    by_contra h
    obtain ⟨p, hp, hpU, hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpS : p ∈ S := hQS ▸ Nat.mem_primeFactors.mpr ⟨hp, hpQ, hQ.ne'⟩
    have hppow : p ∣ q p := dvd_pow_self _ (hp.factorization_pos_of_dvd hQ.ne' hpQ).ne'
    have hpterm := Nat.modEq_zero_iff_dvd.mp
      (((hmodU p hpS).of_dvd hppow).symm.trans (Nat.modEq_zero_iff_dvd.mpr hpU))
    rcases hp.dvd_mul.mp hpterm with hpt | hpC
    · exact (ht p hpS).1 hpt
    · obtain ⟨v, hv, hpv⟩ := (hp.prime.dvd_finsetProd_iff q).mp hpC
      exact (Finset.mem_erase.mp hv).1
        ((Nat.prime_dvd_prime_iff_eq hp (hS v (Finset.mem_of_mem_erase hv))).mp
          (hp.dvd_of_dvd_pow hpv)).symm
  obtain ⟨r, hrgt, hr, hrU⟩ := exists_prime_inverse hQ.ne' hcop (Q + m + 1)
  let N := Q * r
  have hN : 0 < N := Nat.mul_pos hQ hr.pos
  have hrS : r ∉ S := by
    intro h
    have hrd := (Nat.mem_primeFactors.mp (hQS.symm ▸ h)).2.1
    have := Nat.le_of_dvd hQ hrd
    omega
  have hNS : N.primeFactors = insert r S := by
    change (Q * r).primeFactors = _
    rw [Nat.primeFactors_mul hQ.ne' hr.ne_zero, hQS, Nat.Prime.primeFactors hr,
      Finset.union_comm, Finset.singleton_union]
  let last := (Q - U) * r + 1
  have hadd : U * r + last = N + 1 := by
    dsimp [last, N]
    rw [← add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hU.le]
  have hlastQ : Q ∣ last := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_left_cancel hrU
    rw [hadd, add_zero]
    have hzero : N ≡ 0 [MOD Q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right Q r)
    simpa using hzero.add_right 1
  have hlastR : last ≡ 1 [MOD r] := Nat.mul_modulus_add_modEq_iff.mpr (Nat.ModEq.refl 1)
  let e (p : ℕ) := if p = r then last else r * (t p * C p)
  have heSmall : ∀ p ∈ N.primeFactors, n * e p < N := by
    intro p hp
    rw [hNS, Finset.mem_insert] at hp
    rcases hp with hp | hp
    · subst p
      have hgap : (m + 1) * (Q - U) + 1 ≤ Q := by
        have heq : (m + 1) * (Q - U) + (m + 1) * U = (m + 1) * Q := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hU.le]
        rw [show (m + 1) * Q = m * Q + Q by ring] at heq
        omega
      have hmul := Nat.mul_le_mul_right r hgap
      have hbound : (m + 1) * last < N := by
        change (m + 1) * ((Q - U) * r + 1) < Q * r
        rw [Nat.mul_add, mul_one, ← mul_assoc]
        rw [Nat.add_mul, one_mul] at hmul
        omega
      simpa [e] using (Nat.mul_le_mul_right last (show n ≤ m + 1 by omega)).trans_lt hbound
    · have hpne : p ≠ r := fun h => hrS (h ▸ hp)
      have hh : m * (t p * C p) < Q := by
        rw [← mul_assoc, ← hC p hp]
        exact Nat.mul_lt_mul_of_pos_right (ht p hp).2.1 (hCpos p)
      simp only [e, if_neg hpne, N]
      calc
        n * (r * (t p * C p)) ≤ m * (r * (t p * C p)) := Nat.mul_le_mul_right _ hnm
        _ = m * (t p * C p) * r := by ring
        _ < Q * r := Nat.mul_lt_mul_of_pos_right hh hr.pos
  have hQnR : ¬ r ∣ Q := fun hd => hrS (hQS ▸ Nat.mem_primeFactors.mpr ⟨hr, hd, hQ.ne'⟩)
  have hfacR : N.factorization r = 1 := by
    simp [N, Nat.factorization_mul hQ.ne' hr.ne_zero,
      Nat.factorization_eq_zero_of_not_dvd hQnR, hr.factorization_self]
  have hfac : ∀ p ∈ S, N.factorization p = Q.factorization p := by
    intro p hp
    have hnd : ¬ p ∣ r := fun hd => hrS ((Nat.prime_dvd_prime_iff_eq (hS p hp) hr).mp hd ▸ hp)
    simp [N, Nat.factorization_mul hQ.ne' hr.ne_zero, Nat.factorization_eq_zero_of_not_dvd hnd]
  have hcoord : ∀ p ∈ N.primeFactors, ∀ v ∈ N.primeFactors,
      e p ≡ (if v = p then 1 else 0) [MOD v ^ N.factorization v] := by
    intro p hp v hv
    rw [hNS, Finset.mem_insert] at hp hv
    rcases hp with hp | hp <;> rcases hv with hv | hv
    · subst p v
      simpa [e, hfacR] using hlastR
    · subst p
      have hvne : v ≠ r := fun h => hrS (h ▸ hv)
      simp only [e, if_pos rfl, if_neg hvne, hfac v hv]
      exact Nat.modEq_zero_iff_dvd.mpr ((show q v ∣ Q by rw [← hC v hv]; exact dvd_mul_right _ _).trans hlastQ)
    · subst v
      have hpne : p ≠ r := fun h => hrS (h ▸ hp)
      simpa only [e, if_neg hpne, if_neg hpne.symm, hfacR, pow_one] using
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right r (t p * C p))
    · have hpne : p ≠ r := fun h => hrS (h ▸ hp)
      simp only [e, if_neg hpne, hfac v hv]
      change r * (t p * C p) ≡ (if v = p then 1 else 0) [MOD q v]
      by_cases h : v = p
      · subst v
        rw [if_pos rfl, mul_comm]
        have hd : q p ∣ Q := by rw [← hC p hp]; exact dvd_mul_right _ _
        exact ((hmodU p hp).mul_right r).symm.trans (hrU.of_dvd hd)
      · rw [if_neg h]
        exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_right (hdivC v hv p h) _) _)
  have heInj : Set.InjOn e (↑N.primeFactors : Set ℕ) := by
    intro a ha b hb he
    change a ∈ N.primeFactors at ha
    change b ∈ N.primeFactors at hb
    by_contra hab
    have h1 := hcoord a ha a ha
    have h0 := hcoord b hb a ha
    rw [he, if_pos rfl] at h1
    rw [if_neg hab] at h0
    have hpp := Nat.mem_primeFactors.mp ha
    have hlt : 1 < a ^ N.factorization a :=
      one_lt_pow₀ hpp.1.one_lt (hpp.1.factorization_pos_of_dvd hpp.2.2 hpp.2.1).ne'
    have h := h1.symm.trans h0
    exact (by decide : (1 : ℕ) ≠ 0) (h.eq_of_lt_of_lt hlt (Nat.zero_lt_of_lt hlt))
  have heBound : ∀ k : ℕ, 0 < k → k ≤ n → k ∣ N → ∀ p ∈ N.primeFactors, e p < N / k := by
    intro k hk hkn hkd p hp
    have hlt := (Nat.mul_le_mul_right (e p) hkn).trans_lt (heSmall p hp)
    rw [← Nat.mul_div_cancel' hkd] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hBasis : basis N = N.primeFactors.image e := by
    apply basis_image hN.ne' _ hcoord
    simpa using heBound 1 (by decide) hn (one_dvd N)
  have hsum : (∑ x ∈ basis N, x) = N + 1 := by
    rw [hBasis, Finset.sum_image (fun a ha b hb hab => heInj ha hb hab), hNS,
      Finset.sum_insert hrS]
    have hsumS : (∑ p ∈ S, e p) = r * U := by
      rw [show r * U = ∑ p ∈ S, r * (t p * C p) by simp [U, Finset.mul_sum]]
      apply Finset.sum_congr rfl
      intro p hp
      have hpne : p ≠ r := fun h => hrS (h ▸ hp)
      exact if_neg hpne
    rw [hsumS, show e r = last by simp [e]]
    simpa [add_comm, mul_comm] using hadd
  refine ⟨N, hN, ?_⟩
  intro k hk
  have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hkf := Nat.dvd_factorial hk0 hkn
  have hkd : k ∣ N := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hkf B) r)
  have hkm : k * (N / k) = N := Nat.mul_div_cancel' hkd
  have hm0 : 0 < N / k := Nat.div_pos (Nat.le_of_dvd hN hkd) hk0
  have hMN : N / k ∣ N := ⟨k, by rw [mul_comm, hkm]⟩
  have hBM : B * r ∣ N / k := by
    obtain ⟨b, hb⟩ := hkf
    refine ⟨b, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hk0
    rw [hkm, show N = n.factorial * B * r by rfl, hb]
    ring
  have hMS : (N / k).primeFactors = N.primeFactors := by
    apply Finset.Subset.antisymm (Nat.primeFactors_mono hMN hN.ne')
    rw [show N.primeFactors = (B * r).primeFactors by
      rw [hNS, Nat.primeFactors_mul hB.ne' hr.ne_zero, hBS, Nat.Prime.primeFactors hr,
        Finset.union_comm, Finset.singleton_union]]
    exact Nat.primeFactors_mono hBM hm0.ne'
  have hBM' : basis (N / k) = N.primeFactors.image e := by
    rw [← hMS]
    apply basis_image hm0.ne'
    · intro p hp
      exact heBound k hk0 hkn hkd p (hMS ▸ hp)
    · intro p hp v hv
      apply Nat.ModEq.of_dvd (pow_dvd_pow v ((Nat.factorization_le_iff_dvd hm0.ne' hN.ne').2 hMN v))
      exact hcoord p (hMS ▸ hp) v (hMS ▸ hv)
  have hcard : 2 ≤ (N / k).primeFactors.card := by
    rw [hMS, hNS, Finset.card_insert_of_notMem hrS]
    omega
  refine ⟨hkd, hcard, hBM'.trans hBasis.symm, ?_⟩
  rw [hBM'.trans hBasis.symm, hsum, hkm]

end OMA.P_oeis_a335082

open OMA.P_oeis_a335082

theorem OMA.solution : type_of% @OMA.S_oeis_a335082.main := by
  exact chain
