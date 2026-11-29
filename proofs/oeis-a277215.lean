import OMAStatements.S_oeis_a277215
import Mathlib

namespace OMA.P_oeis_a277215

open Function OMA.S_oeis_a277215

private theorem power_witness (n : ℕ) :
    ∃ q e : ℕ, 1 < q ∧ 1 ≤ e ∧ q % 3 ≠ 0 ∧ 3 ^ (n + 1) * q = 2 ^ e + 1 := by
  induction n with
  | zero =>
    exact ⟨11, 5, by decide, by decide, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨q, e, hq, he, hq3, hpower⟩ := ih
    have hpos : 0 < 3 ^ n * q := Nat.mul_pos (by positivity) (by omega)
    obtain ⟨b, hb⟩ : ∃ b : ℕ, 3 ^ n * q = b + 1 := ⟨3 ^ n * q - 1, by omega⟩
    have hscaled : 3 ^ (n + 1) * q = 3 * (b + 1) := by
      rw [pow_succ', mul_assoc, hb]
    have hbase : 2 ^ e = 3 * b + 2 := by omega
    let c := 3 * (b * (b + 1)) + 1
    have hc : 0 < c := by dsimp [c]; omega
    have hc3 : c % 3 = 1 := by dsimp [c]; omega
    refine ⟨q * c, e * 3, ?_, by omega, ?_, ?_⟩
    · exact lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ hc)
    · rw [Nat.mul_mod, hc3, mul_one, Nat.mod_mod]
      exact hq3
    · calc
        3 ^ (n + 1 + 1) * (q * c) = (3 ^ (n + 1) * q) * (3 * c) := by
          rw [pow_succ' 3 (n + 1)]
          ring
        _ = 2 ^ (e * 3) + 1 := by
          rw [hscaled, pow_mul, hbase]
          dsimp [c]
          ring

private theorem half (a : ℕ) : collatz (2 * a) = a := by
  unfold collatz
  rw [if_neg (by omega), if_pos (by omega)]
  omega

private theorem triple (a : ℕ) (ha : 1 < a) :
    collatz (2 * a - 1) = 2 * (3 * a - 1) := by
  unfold collatz
  rw [if_neg (by omega), if_neg (by omega)]
  omega

private theorem pow_two_iterate (k t : ℕ) :
    (collatz^[t]) (2 ^ k) = 2 ^ (k - t) := by
  induction t generalizing k with
  | zero => simp
  | succ t ih =>
    cases k with
    | zero =>
      simpa only [pow_zero, Nat.zero_sub] using
        (iterate_fixed (f := collatz) (x := 1) (by decide) (t + 1))
    | succ k =>
      rw [iterate_succ_apply, pow_succ', half, ih, Nat.succ_sub_succ_eq_sub]

private theorem scaled_prefix (n q j : ℕ) (hj : j < n) :
    q * 2 ^ (n - j) * 3 ^ j = 2 * (q * 2 ^ (n - (j + 1)) * 3 ^ j) := by
  rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]
  ring

private theorem scaled_gt_one (q i j : ℕ) (hq : 1 < q) :
    1 < q * 2 ^ i * 3 ^ j := by
  have h2 : 0 < (2 : ℕ) ^ i := by positivity
  have h3 : 0 < (3 : ℕ) ^ j := by positivity
  exact hq.trans_le ((Nat.le_mul_of_pos_right _ h2).trans (Nat.le_mul_of_pos_right _ h3))

private theorem even_iterate (n q j : ℕ) (hq : 1 < q) (hj : j ≤ n) :
    (collatz^[2 * j]) (start n q) = 2 * (q * 2 ^ (n - j) * 3 ^ j - 1) := by
  induction j with
  | zero => simp [start]
  | succ j ih =>
    have hjn : j < n := by omega
    rw [show 2 * (j + 1) = 2 + 2 * j by omega,
      iterate_add_apply, ih hjn.le, scaled_prefix n q j hjn]
    change collatz (collatz (2 * (2 * (q * 2 ^ (n - (j + 1)) * 3 ^ j) - 1))) = _
    rw [half, triple _ (scaled_gt_one _ _ _ hq), pow_succ 3 j]
    have hinner : 3 * (q * 2 ^ (n - (j + 1)) * 3 ^ j) =
        q * 2 ^ (n - (j + 1)) * (3 ^ j * 3) := by ring
    rw [hinner]

private theorem odd_iterate (n q j : ℕ) (hq : 1 < q) (hj : j < n) :
    (collatz^[2 * j + 1]) (start n q) = q * 2 ^ (n - j) * 3 ^ j - 1 := by
  rw [iterate_succ_apply', even_iterate n q j hq hj.le, half]

private theorem scaled_le (n q j : ℕ) (hj : j ≤ n) :
    q * 2 ^ (n - j) * 3 ^ j ≤ q * 3 ^ n := by
  have hpow : (2 : ℕ) ^ (n - j) ≤ 3 ^ (n - j) :=
    Nat.pow_le_pow_left (by decide) _
  calc
    q * 2 ^ (n - j) * 3 ^ j ≤ q * 3 ^ (n - j) * 3 ^ j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ = q * 3 ^ n := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj]

private theorem start_mod (n q : ℕ) (hq : 1 < q) (hq3 : q % 3 ≠ 0) :
    start n q % 3 ≠ 1 := by
  intro h
  have hpos : 0 < q * 2 ^ n := Nat.mul_pos (by omega) (by positivity)
  have hs : start n q + 2 = 2 * (q * 2 ^ n) := by unfold start; omega
  have hd : 3 ∣ 2 * (q * 2 ^ n) := by
    rw [← hs]
    exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hqpow : 3 ∣ q * 2 ^ n := (Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide)
  rcases Nat.prime_three.dvd_mul.mp hqpow with hdiv | hdiv
  · exact hq3 (Nat.dvd_iff_mod_eq_zero.mp hdiv)
  · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hdiv)

private theorem odd_of_power {n q e : ℕ} (he : 1 ≤ e)
    (hp : 3 ^ n * q = 2 ^ e + 1) : q % 2 = 1 := by
  have h3 : (3 : ℕ) ^ n % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have h2 : (2 : ℕ) ^ e % 2 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [pow_succ']
    omega
  have hm := congrArg (fun x : ℕ => x % 2) hp
  change (3 ^ n * q) % 2 = (2 ^ e + 1) % 2 at hm
  rw [Nat.mul_mod, h3, one_mul, Nat.mod_mod, Nat.add_mod, h2] at hm
  exact hm

private theorem trajectory_bound (n q e : ℕ) (hq : 1 < q)
    (hend : (collatz^[2 * n]) (start n q) = endpoint n q)
    (hpow : endpoint n q = 2 ^ e) (t : ℕ) :
    (collatz^[t]) (start n q) ≤ endpoint n q := by
  by_cases ht : 2 * n ≤ t
  · rw [← Nat.sub_add_cancel ht, iterate_add_apply, hend, hpow, pow_two_iterate]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  · let j := t / 2
    have hj : j < n := by dsimp [j]; omega
    have hscale := scaled_le n q j hj.le
    by_cases heven : t % 2 = 0
    · rw [show t = 2 * j by dsimp [j]; omega, even_iterate n q j hq hj.le]
      unfold endpoint
      omega
    · rw [show t = 2 * j + 1 by dsimp [j]; omega, odd_iterate n q j hq hj]
      unfold endpoint
      omega

theorem exists_admissible (n : ℕ) : ∃ q : ℕ, Admissible n q := by
  cases n with
  | zero =>
    refine ⟨1, by decide, by decide, by decide, ?_, by decide, by decide,
      Or.inl (by decide), ?_⟩
    · intro j hj
      omega
    · intro t
      change (collatz^[t]) 0 ≤ 0
      rw [iterate_fixed (f := collatz) (x := 0) (by decide)]
  | succ n =>
    obtain ⟨q, e, hq, he, hq3, hpower⟩ := power_witness n
    have hendpoint : endpoint (n + 1) q = 2 ^ (e + 1) := by
      rw [endpoint, mul_comm q, hpower, Nat.add_sub_cancel, pow_succ']
    have hfinish : (collatz^[2 * (n + 1)]) (start (n + 1) q) = endpoint (n + 1) q := by
      rw [even_iterate (n + 1) q (n + 1) hq le_rfl]
      simp [endpoint]
    refine ⟨q, odd_of_power he hpower, hq3, start_mod _ _ hq hq3, ?_, hfinish, ?_,
      Or.inr ?_, trajectory_bound _ _ _ hq hfinish hendpoint⟩
    · intro j hj
      constructor
      · rw [even_iterate _ _ _ hq hj.le, scaled_prefix _ _ _ hj]
        have hA := scaled_gt_one q (n + 1 - (j + 1)) j hq
        omega
      · rw [odd_iterate _ _ _ hq hj, scaled_prefix _ _ _ hj]
        have hA := scaled_gt_one q (n + 1 - (j + 1)) j hq
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
      rw [hendpoint, pow_succ', pow_succ']
      omega
    · refine ⟨e + 1 + 2 * (n + 1), ?_⟩
      rw [iterate_add_apply, hfinish, hendpoint, pow_two_iterate, Nat.sub_self, pow_zero]

end OMA.P_oeis_a277215

theorem OMA.solution : type_of% @OMA.S_oeis_a277215.main := by
  exact OMA.P_oeis_a277215.exists_admissible
