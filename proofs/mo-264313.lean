import OMAStatements.S_mo_264313
import Mathlib

open OMA.S_mo_264313

namespace OMA.P_mo_264313

open MvPolynomial

variable {k : Type*} [Field k]

private def basisVector (j : Fin 4) : Fin 4 → k :=
  Pi.single j 1

private def direction {r : ℕ} : Fin (r + 1) → Fin 4 → k :=
  Fin.cases (basisVector 2) (fun j => basisVector 1 + (j.val : k) • basisVector 3)

private theorem direction_zero_coord {r : ℕ} (i : Fin (r + 1)) :
    (direction (k := k) i) 0 = 0 := by
  cases i using Fin.cases <;>
    norm_num [direction, basisVector, Pi.single_apply, Pi.add_apply, Pi.smul_apply, Fin.ext_iff]

private theorem direction_ne_zero {r : ℕ} (i : Fin (r + 1)) :
    direction (k := k) i ≠ 0 := by
  intro h
  cases i using Fin.cases with
  | zero =>
    have hc := congrFun h 2
    norm_num [direction, basisVector, Pi.single_apply] at hc
  | succ j =>
    have hc := congrFun h 1
    norm_num [direction, basisVector, Pi.single_apply, Pi.add_apply, Pi.smul_apply,
      Fin.ext_iff] at hc

private theorem direction_eq_of_smul [CharZero k] {r : ℕ} (i j : Fin (r + 1))
    (t : k) (h : t • direction (k := k) j = direction i) : i = j := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · have hc := congrFun h 2
    norm_num [direction, basisVector, Pi.single_apply, Pi.add_apply, Pi.smul_apply,
      Fin.ext_iff] at hc
  · have hc := congrFun h 1
    norm_num [direction, basisVector, Pi.single_apply, Pi.add_apply, Pi.smul_apply,
      Fin.ext_iff] at hc
  · rename_i i j
    have ht : t = 1 := by
      have hc := congrFun h 1
      simpa [direction, basisVector, Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        using hc
    have hc := congrFun h 3
    have hval : (j.val : k) = (i.val : k) := by
      simpa [ht, direction, basisVector, Pi.single_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] using hc
    exact congrArg Fin.succ (Fin.ext (Nat.cast_injective hval.symm))

private theorem distinct_lines [CharZero k] (r : ℕ) :
    Function.Injective (fun i : Fin (r + 1) => lineThrough (0 : Fin 4 → k) (direction i)) := by
  intro i j hij
  change lineThrough (0 : Fin 4 → k) (direction i) = lineThrough 0 (direction j) at hij
  have hm : direction (k := k) i ∈ lineThrough 0 (direction j) := by
    rw [← hij]
    exact ⟨1, by simp⟩
  obtain ⟨t, ht⟩ := hm
  exact direction_eq_of_smul i j t (by simpa using ht)

private noncomputable def hypersurfacePolynomial : MvPolynomial (Fin 4) k :=
  X 0 + X 1 * X 2

private theorem hypersurface_degree : (hypersurfacePolynomial (k := k)).totalDegree = 2 := by
  have hmul : (X 1 * X 2 : MvPolynomial (Fin 4) k).totalDegree = 2 := by
    simp [totalDegree_mul_of_isDomain]
  unfold hypersurfacePolynomial
  rw [totalDegree_add_eq_right_of_totalDegree_lt, hmul]
  simp [hmul]

private theorem vanishes_on_lines {r : ℕ} (i : Fin (r + 1)) (t : k) :
    eval (t • direction (k := k) i) hypersurfacePolynomial = 0 := by
  cases i using Fin.cases <;>
    norm_num [hypersurfacePolynomial, direction, basisVector, Pi.single_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Fin.ext_iff]

end OMA.P_mo_264313

open OMA.P_mo_264313

theorem OMA.solution : type_of% @OMA.S_mo_264313.main := by
  intro k _ _
  refine ⟨4, 2, ?_⟩
  intro N
  let v : Fin (N + 1 + 1) → Fin 4 → k := direction
  let H := Submodule.span k (Set.range v)
  have hH : H ≤ LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ : Fin 4 => k) 0) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact direction_zero_coord i
  have hproper : H ≠ ⊤ := by
    intro htop
    have he : (basisVector (k := k) 0) ∈ H := by simp [htop]
    have hzero : (basisVector (k := k) 0) 0 = 0 := hH he
    norm_num [basisVector, Pi.single_apply] at hzero
  refine ⟨N + 1 + 1, by omega, hypersurfacePolynomial, 0, H, v, hypersurface_degree,
    ?_, ?_, ?_, direction_ne_zero, distinct_lines (N + 1), rfl, ?_, ?_⟩
  · simpa [Module.finrank_pi] using Submodule.finrank_lt hproper
  · simp [hypersurfacePolynomial]
  · refine ⟨0, ?_⟩
    norm_num [hypersurfacePolynomial, MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff]
  · intro i t
    simpa [v] using vanishes_on_lines i t
  · have he₁ : (basisVector (k := k) 1) ∈ H := by
      apply Submodule.subset_span
      refine ⟨Fin.succ 0, ?_⟩
      simp only [v, direction, Fin.cases_succ, Fin.val_zero, Nat.cast_zero, zero_smul, add_zero]
    have he₂ : (basisVector (k := k) 2) ∈ H :=
      Submodule.subset_span ⟨0, rfl⟩
    refine ⟨basisVector 1 + basisVector 2, H.add_mem he₁ he₂, ?_⟩
    norm_num [hypersurfacePolynomial, basisVector, Pi.single_apply, Pi.add_apply, Fin.ext_iff]
