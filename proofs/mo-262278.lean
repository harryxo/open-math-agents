import OMAStatements.S_mo_262278
import Mathlib

namespace OMA.P_mo_262278

/-- The zero map. -/
def a : ℕ → ℕ := fun _ => 0

/-- The map fixing `0` and adding `1` to every positive number. -/
def b : ℕ → ℕ := fun n => if n = 0 then 0 else n + 1

lemma a_iter_succ (n k : ℕ) : a^[n + 1] k = 0 := by
  rw [Function.iterate_succ_apply']
  rfl

lemma b_iter (m k : ℕ) : b^[m] k = if k = 0 then 0 else k + m := by
  induction m with
  | zero => split_ifs with h <;> simp [h]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold b
    split_ifs <;> (try simp_all) <;> omega

end OMA.P_mo_262278

open OMA.P_mo_262278 in
theorem OMA.solution : type_of% @OMA.S_mo_262278.main := by
  refine ⟨a, b, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m m'
    cases n with
    | zero =>
      rw [b_iter m 0]
      simp
    | succ n =>
      have hb : b^[m] (n + 1) = (n + m) + 1 := by
        rw [b_iter]
        split_ifs <;> (try simp_all) <;> omega
      rw [hb, a_iter_succ, a_iter_succ, a_iter_succ]
  · intro m n n'
    cases n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, zero_add]
      rw [b_iter m 0]
      simp
    | succ n =>
      rw [a_iter_succ]
      simp only [b_iter]
      split_ifs <;> (try simp_all) <;> omega
  · rintro ⟨p, h1, -⟩
    have h := h1 1
    simp [a] at h
  · rintro ⟨p, -, h2⟩
    have h := h2 1
    simp [b] at h
  · rintro ⟨h1, -⟩
    have h := h1 2
    simp [a] at h
