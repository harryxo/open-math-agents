import OMAStatements.S_mo_452076
import Mathlib

namespace OMA.P_mo_452076

open ArithmeticFunction OMA.S_mo_452076

theorem a_eq (n k : ℕ) (hn : n ≠ 0) :
    a (Nat.gcd n k) = ∑ d ∈ n.divisors, if d ∣ k then (d : ℤ) * moebius d else 0 := by
  rw [a, ← Finset.sum_filter]
  congr 1
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    exact ⟨⟨h1, hn⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left hn |> fun h => h⟩

theorem inner (n d : ℕ) (hd : d ∣ n) (hd0 : 0 < d) :
    ∑ k ∈ Finset.Icc 1 n, (if d ∣ k then (1 : ℚ) / k else 0) = 1 / d * H (n / d) := by
  rw [← Finset.sum_filter, H, Finset.mul_sum]
  symm
  apply Finset.sum_nbij' (fun j => d * j) (fun k => k / d)
  · intro j hj
    simp only [Finset.mem_Icc,
      Finset.mem_coe, Finset.mem_filter] at hj ⊢
    refine ⟨⟨?_, ?_⟩, Dvd.intro j rfl⟩
    · nlinarith
    · have := (Nat.le_div_iff_mul_le hd0).mp hj.2
      linarith [mul_comm j d]
  · intro k hk
    simp only [Finset.mem_Icc,
      Finset.mem_coe, Finset.mem_filter] at hk ⊢
    obtain ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩ := hk
    rw [Nat.mul_div_cancel_left m hd0]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos m with h | h
      · simp [h] at h1
      · exact h
    · exact Nat.div_le_div_right h2 |> fun h => by rwa [Nat.mul_div_cancel_left m hd0] at h
  · intro j _
    simp [Nat.mul_div_cancel_left j hd0]
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
    exact Nat.mul_div_cancel' hk.2
  · intro j _
    push_cast
    rw [one_div_mul_one_div]

end OMA.P_mo_452076

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_452076.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  simp_rw [OMA.P_mo_452076.a_eq n _ hn0]
  push_cast
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have key := OMA.P_mo_452076.inner n d hdn hd0
  have e : ∀ k ∈ Finset.Icc 1 n,
      (if d ∣ k then ((d : ℚ) * (moebius d : ℚ)) else 0) / (k : ℚ) =
        ((d : ℚ) * (moebius d : ℚ)) * (if d ∣ k then (1 : ℚ) / k else 0) := by
    intro k _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, key]
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
  field_simp
