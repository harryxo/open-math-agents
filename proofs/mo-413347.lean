import OMAStatements.S_mo_413347
import Mathlib

open OMA.S_mo_413347

namespace OMA.P_mo_413347

universe u

/-- The class is defined by the existence of a commutative quotient with square-zero kernel. -/
private def SquareZeroCommQuotient (R : Type u) [Ring R] : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (f : R →+* S),
    Function.Surjective f ∧ ∀ x y : R, f x = 0 → f y = 0 → x * y = 0

private theorem unit_of_unit_image {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f)
    (hker : ∀ x y : R, f x = 0 → f y = 0 → x * y = 0)
    {a : R} (ha : IsUnit (f a)) : IsUnit a := by
  have unit_over_one (x : R) (hx : f x = 1) : IsUnit x := by
    have h : f (x - 1) = 0 := by simp [hx]
    have hn : IsNilpotent (x - 1) := ⟨2, by simpa only [pow_two] using hker _ _ h h⟩
    simpa using hn.isUnit_add_one
  obtain ⟨z, haz, hza⟩ := isUnit_iff_exists.mp ha
  obtain ⟨b, hb⟩ := hf z
  have hab : f (a * b) = 1 := by simpa only [map_mul, hb] using haz
  have hba : f (b * a) = 1 := by simpa only [map_mul, hb] using hza
  obtain ⟨c, hc⟩ := (unit_over_one (a * b) hab).exists_right_inv
  obtain ⟨d, hd⟩ := (unit_over_one (b * a) hba).exists_left_inv
  exact isUnit_iff_exists_and_exists.mpr
    ⟨⟨b * c, by simpa only [mul_assoc] using hc⟩,
     ⟨d * b, by simpa only [mul_assoc] using hd⟩⟩

private theorem property_of_quotient {R : Type u} [Ring R]
    (h : SquareZeroCommQuotient R) : PropertyP R := by
  obtain ⟨S, _, f, hf, hker⟩ := h
  intro a ha
  have hnonunit : ¬ IsUnit (f a) := fun hu => ha (unit_of_unit_image f hf hker hu)
  obtain ⟨J, hJ, haJ⟩ := exists_max_ideal_of_mem_nonunits hnonunit
  let _ : J.IsMaximal := hJ
  let g : R →+* S ⧸ J := (Ideal.Quotient.mk J).comp f
  refine ⟨TwoSidedIdeal.ker g, (TwoSidedIdeal.mem_ker g).2 ?_, ?_, ?_⟩
  · exact Ideal.Quotient.eq_zero_iff_mem.2 haJ
  · intro h
    have hz := (TwoSidedIdeal.mem_ker g).1 h
    rw [map_one] at hz
    exact one_ne_zero hz
  · intro x y hxy
    rw [TwoSidedIdeal.mem_ker, map_mul] at hxy
    simpa only [TwoSidedIdeal.mem_ker] using mul_eq_zero.mp hxy

private theorem polynomial_quotient {R : Type u} [Ring R]
    (h : SquareZeroCommQuotient R) : SquareZeroCommQuotient (Polynomial R) := by
  obtain ⟨S, _, f, hf, hker⟩ := h
  refine ⟨Polynomial S, inferInstance, Polynomial.mapRingHom f, Polynomial.map_surjective f hf, ?_⟩
  intro p q hp hq
  have coeff_in_kernel (v : Polynomial R) (hv : Polynomial.mapRingHom f v = 0) (n : ℕ) :
      f (v.coeff n) = 0 := by
    simpa only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] using
      congrArg (fun v : Polynomial S => v.coeff n) hv
  ext n
  rw [Polynomial.coeff_mul, Polynomial.coeff_zero]
  exact Finset.sum_eq_zero fun i _ => hker _ _ (coeff_in_kernel p hp i.1) (coeff_in_kernel q hq i.2)

private def upperTriangular (A : Type u) [Ring A] : Subring (Matrix (Fin 2) (Fin 2) A) where
  carrier := {M | M 1 0 = 0}
  zero_mem' := rfl
  one_mem' := by exact Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)
  add_mem' := by
    intro M N hM hN
    change M 1 0 = 0 at hM
    change N 1 0 = 0 at hN
    change M 1 0 + N 1 0 = 0
    simp [hM, hN]
  neg_mem' := by
    intro M hM
    change M 1 0 = 0 at hM
    change -M 1 0 = 0
    simp [hM]
  mul_mem' := by
    intro M N hM hN
    change M 1 0 = 0 at hM
    change N 1 0 = 0 at hN
    change (M * N) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM, hN]

private def diagonalHom (A : Type u) [Ring A] : upperTriangular A →+* A × A where
  toFun M := (M.val 0 0, M.val 1 1)
  map_zero' := rfl
  map_one' := by
    change ((1 : Matrix (Fin 2) (Fin 2) A) 0 0, (1 : Matrix (Fin 2) (Fin 2) A) 1 1) = (1, 1)
    simp
  map_add' _ _ := rfl
  map_mul' M N := by
    have hM : M.val 1 0 = 0 := M.property
    have hN : N.val 1 0 = 0 := N.property
    change ((M.val * N.val) 0 0, (M.val * N.val) 1 1) =
      (M.val 0 0 * N.val 0 0, M.val 1 1 * N.val 1 1)
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM, hN]

private theorem triangular_quotient (A : Type u) [CommRing A] :
    SquareZeroCommQuotient (upperTriangular A) := by
  refine ⟨A × A, inferInstance, diagonalHom A, ?_, ?_⟩
  · rintro ⟨a, b⟩
    exact ⟨⟨!![a, 0; 0, b], rfl⟩, rfl⟩
  · intro M N hM hN
    have hM00 : M.val 0 0 = 0 := congrArg Prod.fst hM
    have hN11 : N.val 1 1 = 0 := congrArg Prod.snd hN
    have hM10 : M.val 1 0 = 0 := M.property
    have hN10 : N.val 1 0 = 0 := N.property
    apply Subtype.ext
    ext i j
    change (M.val * N.val) i j = (0 : Matrix (Fin 2) (Fin 2) A) i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hM00, hN11, hM10, hN10]

private theorem triangular_noncommutative (A : Type u) [Ring A] [Nontrivial A] :
    ∃ M N : upperTriangular A, M * N ≠ N * M := by
  let M : upperTriangular A := ⟨!![1, 0; 0, 0], rfl⟩
  let N : upperTriangular A := ⟨!![0, 1; 0, 0], rfl⟩
  refine ⟨M, N, fun h => ?_⟩
  have hentry := congrArg (fun X : upperTriangular A => X.val 0 1) h
  change (M.val * N.val) 0 1 = (N.val * M.val) 0 1 at hentry
  simp [M, N, Matrix.mul_apply, Fin.sum_univ_two] at hentry

end OMA.P_mo_413347

open OMA.P_mo_413347

theorem OMA.solution : type_of% @OMA.S_mo_413347.main := by
  let C : Set RingCat := {R | (∃ x y : R, x * y ≠ y * x) ∧ SquareZeroCommQuotient R}
  refine ⟨C, ?_, ?_⟩
  · exact ⟨RingCat.of (upperTriangular (ULift ℤ)),
      triangular_noncommutative _, triangular_quotient _⟩
  · intro R hR
    obtain ⟨⟨x, y, hxy⟩, hq⟩ := hR
    refine ⟨⟨x, y, hxy⟩, property_of_quotient hq,
      ⟨⟨Polynomial.C x, Polynomial.C y, ?_⟩, polynomial_quotient hq⟩⟩
    intro h
    apply hxy
    apply Polynomial.C_injective
    simpa only [Polynomial.C_mul] using h
