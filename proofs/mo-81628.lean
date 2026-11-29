import OMAStatements.S_mo_81628
import Mathlib

namespace OMA.P_mo_81628

open AddMonoidAlgebra

abbrev S := AddMonoidAlgebra (ZMod 2) (ZMod 2)

lemma two_eq : (1 + 1 : ZMod 2) = 0 := by decide

noncomputable def y : S := single 0 1 + single 1 1

lemma y_sq : y ^ 2 = 0 := by
  rw [pow_two, y, add_mul, mul_add, mul_add, single_mul_single, single_mul_single,
    single_mul_single, single_mul_single, two_eq]
  simp only [add_zero, zero_add, mul_one]
  rw [show single (0 : ZMod 2) (1 : ZMod 2) + single 1 1 + (single 1 1 + single 0 1) =
      single 0 (1 + 1) + single 1 (1 + 1) by
    rw [single_add, single_add]; abel, two_eq, single_zero, single_zero, add_zero]

lemma y_mem : y ∈ (⊥ : Ideal S).radical := ⟨2, by rw [y_sq]; exact Ideal.zero_mem _⟩

lemma comp_zero : (DirectSum.decompose (grade (ZMod 2) : ZMod 2 → Submodule (ZMod 2) S) y 0 : S)
    = single 0 1 := by
  rw [y, DirectSum.decompose_add, grade.decompose_single, grade.decompose_single]
  rw [DirectSum.add_apply, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide)]
  simp

lemma one_not_mem : (single 0 1 : S) ∉ (⊥ : Ideal S).radical := by
  rintro ⟨n, hn⟩
  rw [← one_def, one_pow, Ideal.mem_bot] at hn
  exact one_ne_zero hn

end OMA.P_mo_81628

theorem OMA.solution : type_of% @OMA.S_mo_81628.main := by
  intro h
  have hh := h (ZMod 2) (ZMod 2) OMA.P_mo_81628.S (AddMonoidAlgebra.grade (ZMod 2)) ⊥
    (Ideal.IsHomogeneous.bot _)
  have := hh 0 OMA.P_mo_81628.y_mem
  rw [OMA.P_mo_81628.comp_zero] at this
  exact OMA.P_mo_81628.one_not_mem this
