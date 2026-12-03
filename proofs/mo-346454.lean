import OMAStatements.S_mo_346454
import Mathlib

namespace OMA.P_mo_346454

open OMA.S_mo_346454

private noncomputable def quadratic (x : ℝ) : ℝ :=
  (x - 1) * (3 * x - 1)

noncomputable def orbit (n : ℕ) (x : ℝ) : ℝ :=
  (1 / 3 : ℝ)^n * quadratic x

theorem orbit_step (n : ℕ) : Step (orbit n) (orbit (n + 1)) := by
  right
  refine ⟨[1 / 3], ?_, ?_, ?_⟩
  · norm_num [List.pairwise_cons]
  · intro x
    constructor
    · intro hx
      have he : x = 1 / 3 := List.mem_singleton.mp hx
      subst x
      norm_num [Set.mem_Ioo, orbit, quadratic]
    · rintro ⟨hx, hz⟩
      change (1 / 3 : ℝ)^n * quadratic x = 0 at hz
      have hne : (1 / 3 : ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
      have hq : (x - 1) * (3 * x - 1) = 0 := (mul_eq_zero.mp hz).resolve_left hne
      apply List.mem_singleton.mpr
      rcases mul_eq_zero.mp hq with h | h
      · linarith [hx.2]
      · linarith
  · intro x _
    simp [stack, orbit, quadratic, pow_succ]
    ring

theorem orbit_changes_sign (n : ℕ) :
    ¬ ((∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ orbit n x) ∨
      (∀ x ∈ Set.Icc (0 : ℝ) 1, orbit n x ≤ 0)) := by
  have hpos : 0 < orbit n 0 := by
    norm_num [orbit, quadratic] <;> positivity
  have hneg : orbit n (2 / 3) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by norm_num [quadratic])
  rintro (h | h)
  · exact (not_le_of_gt hneg) (h (2 / 3) (by norm_num [Set.mem_Icc]))
  · exact (not_le_of_gt hpos) (h 0 (by norm_num [Set.mem_Icc]))

end OMA.P_mo_346454

open OMA.S_mo_346454 OMA.P_mo_346454 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346454.main) := by
  rintro ⟨B, hB⟩
  let p : Polynomial ℤ := 3 * Polynomial.X ^ 2 - 4 * Polynomial.X + 1
  let q : Polynomial ℤ := 1
  have hq : ∀ x ∈ Set.Icc (0 : ℝ) 1, q.eval₂ (Int.castRingHom ℝ) x ≠ 0 := by
    intro x _
    simp [q]
  have hinit : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      orbit 0 x = p.eval₂ (Int.castRingHom ℝ) x / q.eval₂ (Int.castRingHom ℝ) x := by
    intro x _
    simp [p, q, orbit, quadratic, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow]
    ring
  exact orbit_changes_sign _ (hB p q hq orbit hinit orbit_step _ le_rfl)
