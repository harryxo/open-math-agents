import OMAStatements.S_oeis_a399300
import Mathlib

namespace OMA.P_oeis_a399300

open OMA.S_oeis_a399300

private theorem permits_of_bounds {n m : ℕ} {P : Finset ℕ}
    (hcard : P.card = n) (hP : ∀ p ∈ P, p ≤ m ∧ 3 ≤ p ∧ p.Prime)
    (hmiss : ∀ r : ℕ, r.Prime → r ≤ n → MissesResidue P r) : Permits n m := by
  refine ⟨P, Finset.mem_powersetCard.mpr ⟨?_, hcard⟩, ?_⟩
  · intro p hp
    simpa only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] using hP p hp
  · intro r hr hprime
    exact hmiss r hprime (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))

private theorem exists_permits (n : ℕ) : {m : ℕ | Permits n m}.Nonempty := by
  have hinf : ({p : ℕ | p.Prime} \ Set.Iio (max (n + 1) 3)).Infinite :=
    Nat.infinite_setOfPred_prime.diff (Set.finite_Iio _)
  obtain ⟨P, hP, hcard⟩ := hinf.exists_subset_card_eq n
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime ∧ max (n + 1) 3 ≤ p := by
    have h := hP (show p ∈ (P : Set ℕ) from hp)
    exact ⟨h.1, le_of_not_gt h.2⟩
  refine ⟨P.sup id, permits_of_bounds hcard ?_ ?_⟩
  · intro p hp
    obtain ⟨hpp, hpmin⟩ := hprime p hp
    exact ⟨Finset.le_sup (f := id) hp, (le_max_right _ _).trans hpmin, hpp⟩
  · intro r hr hrn
    refine ⟨0, Finset.mem_range.mpr hr.pos, ?_⟩
    intro p hp hzero
    obtain ⟨hpp, hpmin⟩ := hprime p hp
    have heq := (Nat.dvd_prime_two_le hpp hr.two_le).mp (Nat.dvd_of_mod_eq_zero hzero)
    have hpn := (le_max_left (n + 1) 3).trans hpmin
    omega

private theorem misses_of_card_lt {P : Finset ℕ} {r : ℕ} (hcard : P.card < r) :
    MissesResidue P r := by
  classical
  by_contra h
  have hsub : Finset.range r ⊆ P.image (fun p => p % r) := by
    intro t ht
    by_contra hm
    exact h ⟨t, ht, fun p hp heq => hm (Finset.mem_image.mpr ⟨p, hp, heq⟩)⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hle
  exact (Nat.not_le_of_gt hcard) hle

theorem existence : PrimeTuplesConjecture → ∀ n : ℕ, 1 ≤ n →
    ∃ N : ℕ, IsLeast {N : ℕ | Attains n N} N := by
  intro hHL n hn
  let m := congruenceBound n
  have hm : Permits n m := Nat.sInf_mem (exists_permits n)
  have hmin {b : ℕ} (hb : Permits n b) : m ≤ b :=
    Nat.sInf_le (s := {u : ℕ | Permits n u}) hb
  obtain ⟨P, hP, hlocal⟩ := hm
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hP
  have hprimes (p : ℕ) (hp : p ∈ P) : p ≤ m ∧ 3 ≤ p ∧ p.Prime := by
    simpa only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] using hsub hp
  have hPne : P.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hn)
  obtain ⟨p₀, hp₀⟩ := hPne
  have hm3 : 3 ≤ m := (hprimes p₀ hp₀).2.1.trans (hprimes p₀ hp₀).1
  have hmP : m ∈ P := by
    by_contra habs
    have hsmaller : Permits n (m - 1) := permits_of_bounds hcard (by
      intro p hp
      obtain ⟨hpm, hp3, hprime⟩ := hprimes p hp
      have hne : p ≠ m := fun he => habs (he ▸ hp)
      exact ⟨by omega, hp3, hprime⟩) (fun r hr hrn =>
        hlocal r (Finset.mem_range.mpr (by omega)) hr)
    have := hmin hsmaller
    omega
  have hadm (r : ℕ) (hr : r.Prime) : MissesResidue P r := by
    by_cases hrn : r ≤ n
    · exact hlocal r (Finset.mem_range.mpr (by omega)) hr
    · exact misses_of_card_lt (by omega)
  obtain ⟨N, hN, hNprime⟩ := hHL P ⟨p₀, hp₀⟩ hadm (2 * m + 2)
  have hNeven : Even N := by
    obtain ⟨hp₀m, hp₀min, hp₀prime⟩ := hprimes p₀ hp₀
    have hs : p₀ + (N - p₀) = N := by omega
    rw [← hs]
    exact (hp₀prime.odd_of_ne_two (by omega)).add_odd
      ((hNprime p₀ hp₀).odd_of_ne_two (by omega))
  have hsubset : P ⊆ goldbachPrefix N m := by
    intro p hp
    obtain ⟨hpm, _, hprime⟩ := hprimes p hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hprime, by omega, hNprime p hp⟩
  have hmGold : m ∈ goldbachPrefix N m := hsubset hmP
  have hnle : n ≤ m + 1 := by
    have hs : P ⊆ Finset.range (m + 1) :=
      fun p hp => (Finset.mem_filter.mp (hsub hp)).1
    simpa only [hcard, Finset.card_range] using Finset.card_le_card hs
  have hGold (p : ℕ) (hp : p ∈ goldbachPrefix N m) :
      p ≤ m ∧ p.Prime ∧ (N - p).Prime := by
    obtain ⟨hpm, hprime, _, hprime'⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hpm), hprime, hprime'⟩
  have hGoldCard : (goldbachPrefix N m).card = n := by
    have hge := Finset.card_le_card hsubset
    rw [hcard] at hge
    by_contra hne
    have hbig : n ≤ ((goldbachPrefix N m).erase m).card := by
      rw [Finset.card_erase_of_mem hmGold]
      omega
    obtain ⟨Q, hQ, hQcard⟩ := Finset.exists_subset_card_eq hbig
    have hsmaller : Permits n (m - 1) := by
      refine permits_of_bounds hQcard ?_ ?_
      · intro p hp
        obtain ⟨hpm, hmem⟩ := Finset.mem_erase.mp (hQ hp)
        obtain ⟨hpmax, hprime, hprime'⟩ := hGold p hmem
        have hp2 : p ≠ 2 := by
          intro he
          have hdiv : 2 ∣ N - p := Nat.dvd_of_mod_eq_zero (by
            have := Nat.even_iff.mp hNeven
            omega)
          have := (Nat.dvd_prime_two_le hprime' (by decide : 2 ≤ 2)).mp hdiv
          omega
        exact ⟨by omega, by have := hprime.two_le; omega, hprime⟩
      · intro r hr hrn
        refine ⟨N % r, Finset.mem_range.mpr (Nat.mod_lt N hr.pos), ?_⟩
        intro p hp he
        obtain ⟨hpmax, _, hprime'⟩ := hGold p (Finset.mem_erase.mp (hQ hp)).2
        have hdiv : r ∣ N - p := (Nat.modEq_iff_dvd' (by omega : p ≤ N)).mp he
        have := (Nat.dvd_prime_two_le hprime' hr.two_le).mp hdiv
        omega
    have := hmin hsmaller
    omega
  have hNattains : Attains n N := ⟨hNeven, hmGold, hGoldCard⟩
  exact ⟨sInf {N : ℕ | Attains n N}, isLeast_csInf ⟨N, hNattains⟩⟩

end OMA.P_oeis_a399300

theorem OMA.solution : type_of% @OMA.S_oeis_a399300.main := by
  exact OMA.P_oeis_a399300.existence
