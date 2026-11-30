import OMAReductions.R_Erdos850_erdos_850_R1
import Mathlib

/-!
Take y = x + d. Each of the six factors divides d ^ k, so every prime dividing x + j or
x + j + d divides d, hence divides the other one: the prime factor sets agree for j = 0, 1, 2.
-/

namespace Erdos850Bridge

theorem key (a d k : ℕ) (ha0 : a ≠ 0) (ha : a ∣ d ^ k) (hb : a + d ∣ d ^ k) :
    a.primeFactors = (a + d).primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpa, _⟩
    have hpd : p ∣ d := hp.dvd_of_dvd_pow (hpa.trans ha)
    exact ⟨hp, dvd_add hpa hpd, by omega⟩
  · rintro ⟨hp, hpa, _⟩
    have hpd : p ∣ d := hp.dvd_of_dvd_pow (hpa.trans hb)
    exact ⟨hp, (Nat.dvd_add_left hpd).mp hpa, ha0⟩

end Erdos850Bridge

theorem OMA.solution : OMA.R_Erdos850_erdos_850_R1.H1 := by
  rintro ⟨x, d, k, hx, hd, hdvd⟩
  have h1 : x ∣ d ^ k := Dvd.dvd.trans
    ⟨(x + 1) * (x + 2) * (x + d) * (x + d + 1) * (x + d + 2), by ring⟩ hdvd
  have h2 : x + 1 ∣ d ^ k := Dvd.dvd.trans
    ⟨x * (x + 2) * (x + d) * (x + d + 1) * (x + d + 2), by ring⟩ hdvd
  have h3 : x + 2 ∣ d ^ k := Dvd.dvd.trans
    ⟨x * (x + 1) * (x + d) * (x + d + 1) * (x + d + 2), by ring⟩ hdvd
  have h4 : x + d ∣ d ^ k := Dvd.dvd.trans
    ⟨x * (x + 1) * (x + 2) * (x + d + 1) * (x + d + 2), by ring⟩ hdvd
  have h5 : x + 1 + d ∣ d ^ k := Dvd.dvd.trans
    ⟨x * (x + 1) * (x + 2) * (x + d) * (x + d + 2), by ring⟩ hdvd
  have h6 : x + 2 + d ∣ d ^ k := Dvd.dvd.trans
    ⟨x * (x + 1) * (x + 2) * (x + d) * (x + d + 1), by ring⟩ hdvd
  refine ⟨x, x + d, by omega, Erdos850Bridge.key x d k (by omega) h1 h4, ?_, ?_⟩
  · have := Erdos850Bridge.key (x + 1) d k (by omega) h2 h5
    rwa [show x + 1 + d = x + d + 1 by omega] at this
  · have := Erdos850Bridge.key (x + 2) d k (by omega) h3 h6
    rwa [show x + 2 + d = x + d + 2 by omega] at this
