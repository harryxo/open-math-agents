import OMAStatements.S_mo_154342
import Mathlib

/-!
Pairs of regular identities force equality between selected operation symbols.
They allow us to express the unit and left division laws of a loop. If this
loop were isotopic to a group, its product would be associative and would
supply the forbidden completion. A five-element loop shows satisfiability.
-/

namespace OMA.P_mo_154342

open OMA.S_mo_154342

private def frame (i j : ℕ) : Term :=
  .app i (.app j (.var 0) (.var 1)) (.var 2)

private def copyEquation (i j : ℕ) : Constraint := .eqn (frame 5 i) (frame 6 j)

private def divisionEquation : Constraint :=
  .eqn (.app 3 (.app 0 (.var 0) (.app 1 (.var 0) (.var 1))) (.var 0))
    (.app 4 (.var 1) (.var 0))

private def rightUnitEquation : Constraint :=
  .eqn (.app 3 (.app 0 (.var 0) (.app 1 (.var 1) (.var 1))) (.var 1))
    (.app 4 (.var 0) (.var 1))

private def leftUnitEquation : Constraint :=
  .eqn (.app 3 (.app 0 (.app 1 (.var 1) (.var 1)) (.var 0)) (.var 1))
    (.app 4 (.var 0) (.var 1))

private def system : List Constraint :=
  [copyEquation 0 7, copyEquation 2 7, copyEquation 3 8, copyEquation 4 8,
    divisionEquation, rightUnitEquation, leftUnitEquation, .noCompletion 0 1 2]

private theorem system_valid (c : Constraint) (hc : c ∈ system) : c.Valid := by
  simp only [system, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Constraint.Valid, copyEquation, frame, divisionEquation, rightUnitEquation,
      leftUnitEquation, Constraint.ops, Term.ops, Term.vars] <;> decide

private def assignment {S : Type} (x y z : S) (n : ℕ) : S :=
  if n = 0 then x else if n = 1 then y else z

private theorem operations_equal {S : Type} {q : ℕ → Op S} (hL : Latin (q 5))
    {i j k : ℕ} (hi : (copyEquation i k).Holds q) (hj : (copyEquation j k).Holds q) :
    q i = q j := by
  funext x y
  apply (hL.2 x).injective
  have h₁ : q 5 (q i x y) x = q 6 (q k x y) x := by
    simpa [copyEquation, frame, Term.eval, assignment] using hi (assignment x y x)
  have h₂ : q 5 (q j x y) x = q 6 (q k x y) x := by
    simpa [copyEquation, frame, Term.eval, assignment] using hj (assignment x y x)
  exact h₁.trans h₂.symm

private theorem isotope_assoc {S : Type} {q : Op S} {e : S}
    (hleft : ∀ x, q e x = x) (hright : ∀ x, q x e = x)
    (hg : GroupIsotope q) (x y z : S) : q (q x y) z = q x (q y z) := by
  obtain ⟨g, a, b, c, h⟩ := hg
  let : Group S := g
  change ∀ x y, c (q x y) = a x * b y at h
  have ha (x : S) : a x = c x * (b e)⁻¹ := by
    have hh : c x = a x * b e := by simpa only [hright] using h x e
    rw [hh, mul_inv_cancel_right]
  have hb (y : S) : b y = (a e)⁻¹ * c y := by
    have hh : c y = a e * b y := by simpa only [hleft] using h e y
    rw [hh, inv_mul_cancel_left]
  have hprod (x y : S) : c (q x y) = c x * ((b e)⁻¹ * (a e)⁻¹) * c y := by
    calc
      c (q x y) = a x * b y := h x y
      _ = _ := by rw [ha x, hb y]; simp only [mul_assoc]
  apply c.injective
  simp only [hprod, mul_assoc]

private theorem system_no_group {S : Type} {q : ℕ → Op S} (hm : Models system q) :
    ¬ GroupIsotope (q 0) := by
  obtain ⟨hne, hl, hs⟩ := hm
  have hp : q 0 = q 2 := operations_equal (hl 5)
    (hs (copyEquation 0 7) (by simp [system])) (hs (copyEquation 2 7) (by simp [system]))
  have hw : q 3 = q 4 := operations_equal (hl 5)
    (hs (copyEquation 3 8) (by simp [system])) (hs (copyEquation 4 8) (by simp [system]))
  have hdiv (x y : S) : q 0 x (q 1 x y) = y := by
    have he : q 3 (q 0 x (q 1 x y)) x = q 4 y x := by
      have h := hs divisionEquation (by simp [system])
      simpa [divisionEquation, Term.eval, assignment] using h (assignment x y x)
    exact ((hl 3).2 x).injective (he.trans (congrFun (congrFun hw y) x).symm)
  obtain ⟨y₀⟩ := hne
  let e := q 1 y₀ y₀
  have hright (x : S) : q 0 x e = x := by
    have he : q 3 (q 0 x e) y₀ = q 4 x y₀ := by
      have h := hs rightUnitEquation (by simp [system])
      simpa [rightUnitEquation, Term.eval, assignment, e] using h (assignment x y₀ x)
    exact ((hl 3).2 y₀).injective (he.trans (congrFun (congrFun hw x) y₀).symm)
  have hleft (x : S) : q 0 e x = x := by
    have he : q 3 (q 0 e x) y₀ = q 4 x y₀ := by
      have h := hs leftUnitEquation (by simp [system])
      simpa [leftUnitEquation, Term.eval, assignment, e] using h (assignment x y₀ x)
    exact ((hl 3).2 y₀).injective (he.trans (congrFun (congrFun hw x) y₀).symm)
  intro hG
  have hnc := hs (.noCompletion 0 1 2) (by simp [system])
  apply hnc
  refine ⟨q 0, hl 0, fun x y z => ?_⟩
  calc
    q 0 (q 0 x y) (q 1 y z) = q 0 x (q 0 y (q 1 y z)) :=
      isotope_assoc hleft hright hG x y (q 1 y z)
    _ = q 2 x z := by rw [hdiv, hp]

private def productTable : Op (Fin 5) :=
  ![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![2, 3, 4, 0, 1],
    ![3, 4, 1, 2, 0], ![4, 2, 0, 1, 3]]

private def divisionTable : Op (Fin 5) :=
  ![![0, 1, 2, 3, 4], ![1, 0, 4, 2, 3], ![3, 4, 0, 1, 2],
    ![4, 2, 3, 0, 1], ![2, 3, 1, 4, 0]]

private def finiteOp (i : ℕ) : Op (Fin 5) := if i = 1 then divisionTable else productTable

private theorem finite_model : Models system finiteOp := by
  have hm : Latin productTable := by
    unfold Latin Function.Bijective Function.Injective Function.Surjective
    decide
  have hd : Latin divisionTable := by
    unfold Latin Function.Bijective Function.Injective Function.Surjective
    decide
  have hdiv : ∀ x y : Fin 5, productTable x (divisionTable x y) = y := by decide
  have hself : ∀ x : Fin 5, divisionTable x x = 0 := by decide
  have hright : ∀ x : Fin 5, productTable x 0 = x := by decide
  have hleft : ∀ x : Fin 5, productTable 0 x = x := by decide
  have hz : ∀ x : Fin 5, divisionTable 0 x = x := by decide
  have hcopy (i j : ℕ) (hi : i ≠ 1) (hj : j ≠ 1) : (copyEquation i j).Holds finiteOp := by
    intro v
    simp [frame, Term.eval, finiteOp, hi, hj]
  refine ⟨⟨0⟩, fun i => ?_, ?_⟩
  · by_cases hi : i = 1
    · simpa [finiteOp, hi] using hd
    · simpa [finiteOp, hi] using hm
  · intro c hc
    simp only [system, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcopy 0 7 (by decide) (by decide)
    · exact hcopy 2 7 (by decide) (by decide)
    · exact hcopy 3 8 (by decide) (by decide)
    · exact hcopy 4 8 (by decide) (by decide)
    · intro v
      simp [Term.eval, finiteOp, hdiv]
    · intro v
      simp [Term.eval, finiteOp, hself, hright]
    · intro v
      simp [Term.eval, finiteOp, hself, hleft]
    · rintro ⟨H, _, hH⟩
      have he (x z : Fin 5) : H x z = productTable x z := by
        simpa [finiteOp, hright, hz] using hH x 0 z
      have hbad : H (productTable 1 1) (divisionTable 1 3) = productTable 1 3 := by
        simpa [finiteOp] using hH 1 1 3
      rw [he] at hbad
      exact (by decide : productTable (productTable 1 1) (divisionTable 1 3) ≠
        productTable 1 3) hbad

end OMA.P_mo_154342

open OMA.P_mo_154342 in
theorem OMA.solution : type_of% @OMA.S_mo_154342.main := by
  refine ⟨system, system_valid, ⟨Fin 5, finiteOp, finite_model⟩, ?_⟩
  intro S q h
  exact ⟨copyEquation 0 7, by simp [system], 0, by decide, system_no_group h⟩
