import OMAStatements.S_mo_351287
import Mathlib

namespace OMA.P_mo_351287

/-- `scan m f a b`: starting from the pair `(a, b)` of consecutive Fibonacci residues mod `m`,
the next `f` residues are all nonzero. -/
def scan (m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, a, b => (a != 0) && scan m f b ((a + b) % m)

/-- `findZ m f a b`: one of the next `f` residues is zero. -/
def findZ (m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, a, b => (a == 0) || findZ m f b ((a + b) % m)

lemma fib_mod_step (m k : ℕ) :
    (Nat.fib k % m + Nat.fib (k + 1) % m) % m = Nat.fib (k + 1 + 1) % m := by
  rw [← Nat.add_mod, Nat.fib_add_two]

lemma scan_spec (m : ℕ) : ∀ f k : ℕ,
    scan m f (Nat.fib k % m) (Nat.fib (k + 1) % m) = true →
      ∀ i < f, Nat.fib (k + i) % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro k _ i hi; omega
  | succ f ih =>
    intro k h i hi
    simp only [scan, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h0, h1⟩ := h
    rw [fib_mod_step] at h1
    rcases i with _ | i
    · simpa using h0
    · have := ih (k + 1) h1 i (by omega)
      rwa [show k + 1 + i = k + (i + 1) by omega] at this

lemma findZ_spec (m : ℕ) : ∀ f k : ℕ,
    findZ m f (Nat.fib k % m) (Nat.fib (k + 1) % m) = true →
      ∃ i < f, Nat.fib (k + i) % m = 0 := by
  intro f
  induction f with
  | zero => intro k h; simp [findZ] at h
  | succ f ih =>
    intro k h
    simp only [findZ, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h0 | h1
    · exact ⟨0, by omega, by simpa using h0⟩
    · rw [fib_mod_step] at h1
      obtain ⟨i, hi, hz⟩ := ih (k + 1) h1
      exact ⟨i + 1, by omega, by rwa [show k + (i + 1) = k + 1 + i by omega]⟩

/-- `pairAt m k = (fib k % m, fib (k + 1) % m)`, computed iteratively. -/
def pairAt (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0 % m, 1 % m)
  | k + 1 => match pairAt m k with
    | (a, b) => (b, (a + b) % m)

lemma pairAt_spec (m : ℕ) : ∀ k, pairAt m k = (Nat.fib k % m, Nat.fib (k + 1) % m) := by
  intro k
  induction k with
  | zero => simp [pairAt]
  | succ k ih =>
    simp only [pairAt, ih]
    rw [fib_mod_step]

lemma part1_check : ∀ n < 151, 1 ≤ n → findZ n (2 * n) (1 % n) (1 % n) = true := by
  decide +kernel

lemma part2_check : ∀ j < 4,
    scan (6 * 5 ^ j) (2 * (6 * 5 ^ j) - 1) 1 1 = true ∧
      (pairAt (6 * 5 ^ j) (2 * (6 * 5 ^ j))).1 = 0 := by
  decide +kernel

end OMA.P_mo_351287

open OMA.P_mo_351287 in
theorem OMA.solution : type_of% @OMA.S_mo_351287.main := by
  refine ⟨?_, ?_⟩
  · intro n hn1 hn2
    have hc := part1_check n (by omega) hn1
    have h := findZ_spec n (2 * n) 1 (by simpa using hc)
    obtain ⟨i, hi, hz⟩ := h
    exact ⟨1 + i, by omega, by omega, Nat.dvd_of_mod_eq_zero hz⟩
  · intro j hj
    obtain ⟨hs, hp⟩ := part2_check j (by omega)
    rw [pairAt_spec] at hp
    refine ⟨Nat.dvd_of_mod_eq_zero hp, ?_⟩
    intro k hk1 hk2 hdvd
    have h5 : 0 < 5 ^ j := by positivity
    have hM : 1 < 6 * 5 ^ j := by omega
    have h := scan_spec (6 * 5 ^ j) (2 * (6 * 5 ^ j) - 1) 1
    have h1 : (Nat.fib 1 % (6 * 5 ^ j)) = 1 := by
      rw [Nat.fib_one]; exact Nat.mod_eq_of_lt hM
    have h2 : (Nat.fib (1 + 1) % (6 * 5 ^ j)) = 1 := by
      rw [show (1 : ℕ) + 1 = 2 from rfl, Nat.fib_two]
      exact Nat.mod_eq_of_lt hM
    rw [h1, h2] at h
    have := h hs (k - 1) (by omega)
    rw [show 1 + (k - 1) = k by omega] at this
    exact this (Nat.mod_eq_zero_of_dvd hdvd)
