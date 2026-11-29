import OMAStatements.S_mo_396048
import Mathlib

namespace OMA.P_mo_396048

open Polynomial

lemma comp1 : ((X - C 1 : ℚ[X]).comp (X ^ 2)) = X ^ 2 - C 1 := by
  simp [sub_comp]

lemma comp2 : ((X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2)) = X ^ 4 + C 4 := by
  simp [add_comp, pow_comp]
  ring

lemma fact : ((X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2)) =
    (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2) := by
  rw [comp2]
  simp only [map_ofNat]
  ring

lemma part1 : ¬ Irreducible ((X - C 1 : ℚ[X]).comp (X ^ 2)) := by
  rw [comp1]
  intro h
  have hr : (X ^ 2 - C 1 : ℚ[X]).IsRoot 1 := by simp
  have := Polynomial.degree_eq_one_of_irreducible_of_root h hr
  have hd : (X ^ 2 - C 1 : ℚ[X]).degree = 2 := by compute_degree!
  rw [hd] at this
  exact absurd this (by decide)

lemma part2 : Irreducible (X ^ 2 + C 4 : ℚ[X]) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have : (X ^ 2 + C 4 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [Finset.mem_Icc, this]
    omega
  · intro x hx
    simp at hx
    nlinarith [sq_nonneg x]

lemma deg_ne_zero_1 : (X ^ 2 + C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!

lemma deg_ne_zero_2 : (X ^ 2 - C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!

lemma part3 : ¬ Irreducible ((X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2)) := by
  rw [fact]
  intro h
  rcases h.isUnit_or_isUnit rfl with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [deg_ne_zero_1] at this
    exact absurd this (by decide)
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [deg_ne_zero_2] at this
    exact absurd this (by decide)

end OMA.P_mo_396048

open OMA.P_mo_396048 in
theorem OMA.solution : type_of% @OMA.S_mo_396048.main :=
  ⟨⟨Polynomial.irreducible_X_sub_C 1, part1⟩, part2, part3, fact⟩
