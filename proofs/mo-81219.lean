import OMAStatements.S_mo_81219
import Mathlib

namespace OMA.P_mo_81219

open MvPolynomial

theorem coeff_zero_of_not_dvd {A : Type} [CommRing A] {p : ℕ} (hp : p.Prime)
    (hpA : (p : A) = 0) (c : A) (e : ℕ) (he : ¬ p ∣ e) (h : c * e = 0) : c = 0 := by
  have hcop : Nat.Coprime e p :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr he)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have h1 := congrArg (Int.cast : ℤ → A) huv
  push_cast at h1
  calc c = c * ((u : A) * e + (v : A) * p) := by rw [h1, mul_one]
    _ = (u : A) * (c * e) + (v : A) * c * p := by ring
    _ = 0 := by rw [h, hpA]; ring

theorem dvd_of_mem_support {A σ : Type} [CommRing A] {p : ℕ} (hp : p.Prime)
    (hpA : (p : A) = 0) (f : MvPolynomial σ A) (hpd : ∀ i, pderiv i f = 0)
    (m : σ →₀ ℕ) (hm : m ∈ f.support) (i : σ) : p ∣ m i := by
  classical
  by_contra hdiv
  have hmi : m i ≠ 0 := fun h0 => hdiv (h0 ▸ dvd_zero p)
  obtain ⟨m', hm'def⟩ : ∃ m' : σ →₀ ℕ, m' = m - Finsupp.single i 1 := ⟨_, rfl⟩
  have hm'i : m' i + 1 = m i := by
    rw [hm'def, Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  have hm' : m' + Finsupp.single i 1 = m := by
    ext j
    by_cases hj : i = j
    · subst hj
      rw [Finsupp.add_apply, Finsupp.single_eq_same, hm'i]
    · have hji : (Finsupp.single i 1 : σ →₀ ℕ) j = 0 := by
        rw [Finsupp.single_apply, if_neg hj]
      rw [Finsupp.add_apply, hji, hm'def, Finsupp.tsub_apply, hji]
      omega
  have h1 := coeff_pderiv (i := i) f m'
  rw [hpd i, coeff_zero, hm'] at h1
  have h2 : (m' i : A) + 1 = (m i : A) := by
    rw [← hm'i]
    push_cast
    ring
  rw [h2] at h1
  exact (mem_support_iff.mp hm) (coeff_zero_of_not_dvd hp hpA _ (m i) hdiv h1.symm)

end OMA.P_mo_81219

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_81219.main := by
  intro p hp A _ hpA hperf σ f hf
  have hpd : ∀ i, pderiv i f = 0 := by
    intro i
    rw [← KaehlerDifferential.mvPolynomialBasis_repr_apply, hf, map_zero]
    rfl
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : CharP A p := (CharP.charP_iff_prime_eq_zero hp).mpr hpA
  have : Fact p.Prime := ⟨hp⟩
  choose r hr using hperf
  have hdvd := OMA.P_mo_81219.dvd_of_mem_support hp hpA f hpd
  refine ⟨∑ m ∈ f.support,
    monomial (Finsupp.mapRange (fun k => k / p) (Nat.zero_div p) m) (r (coeff m f)), ?_⟩
  rw [sum_pow_char]
  conv_lhs => rw [as_sum f]
  apply Finset.sum_congr rfl
  intro m hm
  have hq : p • Finsupp.mapRange (fun k => k / p) (Nat.zero_div p) m = m := by
    ext i
    simp [Nat.mul_div_cancel' (hdvd m hm i)]
  rw [monomial_pow, hr, hq]
