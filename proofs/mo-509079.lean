import OMAStatements.S_mo_509079
import Mathlib

namespace OMA.P_mo_509079

noncomputable section

/-!
The counterexample is the natural column module of the lower triangular real algebra
with real top-left entry and complex bottom row. The four retractions below show
that every nonzero indecomposable module is one of four explicitly finite modules.
-/

open Complex

private def triangular : Subalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {a | a 0 1 = 0 ∧ (a 0 0).im = 0}
  mul_mem' {a b} ha hb := by
    change (a * b) 0 1 = 0 ∧ ((a * b) 0 0).im = 0
    change a 0 1 = 0 ∧ (a 0 0).im = 0 at ha
    change b 0 1 = 0 ∧ (b 0 0).im = 0 at hb
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2, Complex.mul_im]
  add_mem' {a b} ha hb := by
    change a 0 1 = 0 ∧ (a 0 0).im = 0 at ha
    change b 0 1 = 0 ∧ (b 0 0).im = 0 at hb
    change a 0 1 + b 0 1 = 0 ∧ (a 0 0 + b 0 0).im = 0
    simp [ha.1, ha.2, hb.1, hb.2]
  algebraMap_mem' r := by
    change Matrix.scalar (Fin 2) (r : ℂ) 0 1 = 0 ∧
      (Matrix.scalar (Fin 2) (r : ℂ) 0 0).im = 0
    simp [Matrix.scalar_apply]

private abbrev A := ↥triangular

private def mat (r : ℝ) (s t : ℂ) : A :=
  ⟨!![(r : ℂ), 0; s, t], by simp [triangular]⟩

private theorem mat_cases (a : A) : ∃ r s t, a = mat r s t := by
  have h : (a.val 0 1 = 0 ∧ (a.val 0 0).im = 0) := a.property
  refine ⟨(a.val 0 0).re, a.val 1 0, a.val 1 1, ?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, h.1]
  exact Complex.ext (by simp) (by simp [h.2])

private theorem mat_mul (r u : ℝ) (s t v w : ℂ) :
    mat r s t * mat u v w = mat (r*u) (s*u+t*v) (t*w) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, Matrix.mul_apply, Fin.sum_univ_two]

private theorem mat_add (r u : ℝ) (s t v w : ℂ) :
    mat r s t + mat u v w = mat (r+u) (s+v) (t+w) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

private theorem mat_zero : mat 0 0 0 = 0 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

private theorem mat_scalar (r : ℝ) : algebraMap ℝ A r = mat r 0 r := by
  apply Subtype.ext
  change Matrix.scalar (Fin 2) (r : ℂ) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.scalar_apply]

private theorem mat_one : mat 1 0 1 = 1 := by
  simpa using (mat_scalar 1).symm

private abbrev e := mat 1 0 0
private abbrev d := mat 0 0 1
private abbrev c (z : ℂ) := mat 0 0 z
private abbrev b (z : ℂ) := mat 0 z 0

private theorem e_add_d : e + d = 1 := by
  simpa only [mat_add, add_zero, zero_add] using mat_one

private theorem act_add {N : Type} [AddCommGroup N] [Module A N] (x : N) :
    e • x + d • x = x := by
  rw [← add_smul, e_add_d, one_smul]

private def action : A →+* Module.End ℂ (Fin 2 → ℂ) where
  toFun a := Matrix.mulVecLin a.val
  map_one' := Matrix.mulVecLin_one
  map_mul' _ _ := Matrix.mulVecLin_mul _ _
  map_zero' := Matrix.mulVecLin_zero
  map_add' _ _ := Matrix.mulVecLin_add _ _

private abbrev M := Fin 2 → ℂ

private abbrev moduleM : Module A M := Module.compHom M action
local instance : Module A M := moduleM
local instance (priority := 10000) : SMul A M := moduleM.toDistribMulAction.toSMul

private theorem act_zero (r : ℝ) (s t : ℂ) (v : M) :
    (mat r s t • v) 0 = r * v 0 := by
  change (Matrix.mulVecLin (mat r s t).val v) 0 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mat]

private theorem act_one (r : ℝ) (s t : ℂ) (v : M) :
    (mat r s t • v) 1 = s * v 0 + t * v 1 := by
  change (Matrix.mulVecLin (mat r s t).val v) 1 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mat]

private def P : Submodule A M where
  carrier := {v | (v 0).im = 0}
  zero_mem' := by simp
  add_mem' {v w} hv hw := by
    change (v 0).im = 0 at hv
    change (w 0).im = 0 at hw
    change (v 0 + w 0).im = 0
    simp [hv, hw]
  smul_mem' a v hv := by
    obtain ⟨r,s,t,rfl⟩ := mat_cases a
    change (v 0).im = 0 at hv
    change ((mat r s t • v) 0).im = 0
    simp [act_zero, hv, Complex.mul_im]

private def V : Submodule A M where
  carrier := {v | v 0 = 0}
  zero_mem' := by simp
  add_mem' {v w} hv hw := by
    change v 0 = 0 at hv
    change w 0 = 0 at hw
    change v 0 + w 0 = 0
    simp [hv, hw]
  smul_mem' a v hv := by
    obtain ⟨r,s,t,rfl⟩ := mat_cases a
    change v 0 = 0 at hv
    change (mat r s t • v) 0 = 0
    simp [act_zero, hv]

private def row : A →+* ℝ where
  toFun a := (a.val 0 0).re
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by change (a.val 0 0 + b.val 0 0).re = _; simp
  map_mul' a b := by
    obtain ⟨r,s,t,rfl⟩ := mat_cases a
    obtain ⟨u,v,w,rfl⟩ := mat_cases b
    simp [mat]

private abbrev U := ℝ
private abbrev moduleU : Module A U := Module.compHom ℝ row
local instance : Module A U := moduleU

private theorem row_act (r : ℝ) (s t : ℂ) (x : U) :
    mat r s t • x = r*x := by
  change ((mat r s t).val 0 0).re * x = _
  simp [mat]


private def vec (z w : ℂ) : M := ![z,w]
private theorem vec_ext {x y : M} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

private theorem vec_eta (v : M) : vec (v 0) (v 1) = v := vec_ext rfl rfl

private def vgen : V := ⟨vec 0 1, rfl⟩
private def pgen : P := ⟨vec 1 0, by change (1 : ℂ).im = 0; simp⟩

private def cyc {N : Type} [AddCommGroup N] [Module A N] (x : N) : A →ₗ[A] N :=
  LinearMap.toSpanSingleton A N x

private theorem cyc_apply {N : Type} [AddCommGroup N] [Module A N] (x : N) (a : A) :
    cyc x a = a • x := rfl

private theorem uFinite : Module.Finite A U := by
  apply Module.Finite.of_surjective (cyc (1 : U))
  intro x
  refine ⟨mat x 0 0, ?_⟩
  simp [cyc_apply, row_act]

private theorem vFinite : Module.Finite A V := by
  apply Module.Finite.of_surjective (cyc vgen)
  intro x
  refine ⟨c (x.val 1), Subtype.ext (vec_ext ?_ ?_)⟩
  · rw [cyc_apply]
    change (c (x.val 1) • vgen.val) 0 = x.val 0
    have h : x.val 0 = 0 := x.property
    simp [act_zero, h]
  · rw [cyc_apply]
    change (c (x.val 1) • vgen.val) 1 = x.val 1
    simp [act_one, vgen, vec]

private theorem pSurj : Function.Surjective (cyc pgen) := by
  intro x
  refine ⟨mat (x.val 0).re (x.val 1) 0, Subtype.ext (vec_ext ?_ ?_)⟩
  · rw [cyc_apply]
    change (mat (x.val 0).re (x.val 1) 0 • pgen.val) 0 = x.val 0
    have h : (x.val 0).im = 0 := x.property
    simpa [act_zero, pgen, vec, h] using Complex.re_add_im (x.val 0)
  · rw [cyc_apply]
    change (mat (x.val 0).re (x.val 1) 0 • pgen.val) 1 = x.val 1
    simp [act_one, pgen, vec]

private theorem mSurj : Function.Surjective ((cyc (vec 1 0)).coprod (cyc (vec I 0))) := by
  intro x
  refine ⟨(mat (x 0).re (x 1) 0, mat (x 0).im 0 0), vec_ext ?_ ?_⟩
  · simp only [LinearMap.coprod_apply, cyc_apply, Pi.add_apply]
    change (mat (x 0).re (x 1) 0 • vec 1 0) 0 +
      (mat (x 0).im 0 0 • vec I 0) 0 = x 0
    simpa [act_zero, vec] using Complex.re_add_im (x 0)
  · simp only [LinearMap.coprod_apply, cyc_apply, Pi.add_apply]
    change (mat (x 0).re (x 1) 0 • vec 1 0) 1 +
      (mat (x 0).im 0 0 • vec I 0) 1 = x 1
    simp [act_one, vec]

private theorem pFinite : Module.Finite A P :=
  Module.Finite.of_surjective _ pSurj

private theorem mFinite : Module.Finite A M :=
  Module.Finite.of_surjective _ mSurj

section ArbitraryModule

variable {N : Type} [AddCommGroup N] [Module A N]

local instance : Module ℝ N := Module.compHom N (algebraMap ℝ A)

private theorem real_act (r : ℝ) (x : N) : (algebraMap ℝ A r) • x = r • x := rfl

private def act (a : A) : N →ₗ[ℝ] N where
  toFun x := a • x
  map_add' := smul_add a
  map_smul' r x := by
    change a • ((algebraMap ℝ A r) • x) = (algebraMap ℝ A r) • (a • x)
    rw [← mul_smul, ← mul_smul, Algebra.commutes]

private theorem act_apply (a : A) (x : N) : act a x = a • x := rfl

private theorem top_mat (r : ℝ) (s t : ℂ) (x : N) :
    e • (mat r s t • x) = r • (e • x) := by
  rw [← mul_smul, ← real_act, ← mul_smul, mat_scalar, mat_mul, mat_mul]
  simp

private theorem arrow_mat (r : ℝ) (s t : ℂ) (x : N) :
    b 1 • (mat r s t • x) = r • (b 1 • x) := by
  rw [← mul_smul, ← real_act, ← mul_smul, mat_scalar, mat_mul, mat_mul]
  simp

private theorem bottom_mat (r : ℝ) (s t : ℂ) (x : N) :
    d • (mat r s t • x) = b s • x + c t • x := by
  rw [← mul_smul, ← add_smul, mat_mul, mat_add]
  simp

private theorem c_real (r : ℝ) (x : N) : c r • x = r • (d • x) := by
  rw [← real_act, ← mul_smul, mat_scalar, mat_mul]
  simp

private theorem c_decompose (z : ℂ) (x : N) :
    c z • x = z.re • (d • x) + z.im • (c I • x) := by
  rw [← real_act, ← real_act, ← mul_smul, ← mul_smul, ← add_smul,
    mat_scalar, mat_scalar, mat_mul, mat_mul, mat_add]
  simp [Complex.re_add_im]

private theorem c_comp (z w : ℂ) (x : N) :
    c z • (c w • x) = c (z*w) • x := by
  rw [← mul_smul, mat_mul]
  simp

private theorem c_arrow (z : ℂ) (x : N) :
    c z • (b 1 • x) = b z • x := by
  rw [← mul_smul, mat_mul]
  simp

private theorem c_bottom (z : ℂ) (x : N) : c z • (d • x) = c z • x := by
  simpa using c_comp z 1 x

private theorem arrow_top (z : ℂ) (x : N) : b z • (e • x) = b z • x := by
  rw [← mul_smul, mat_mul]
  simp

private theorem top_bottom (z : ℂ) (x : N) : e • (c z • x) = 0 := by
  rw [← mul_smul, mat_mul]
  simpa [mat_zero] 

private theorem bottom_top (z : ℂ) (x : N) : c z • (e • x) = 0 := by
  rw [← mul_smul, mat_mul]
  simpa [mat_zero]

private theorem arrow_bottom (z w : ℂ) (x : N) : b z • (c w • x) = 0 := by
  rw [← mul_smul, mat_mul]
  simpa [mat_zero]

private def evalC (l : N →ₗ[ℝ] ℝ) (x : N) : ℂ :=
  ⟨l (d • x), -l (c I • x)⟩

private theorem evalC_zero (l : N →ₗ[ℝ] ℝ) : evalC l 0 = 0 := by
  apply Complex.ext <;> simp [evalC]

private theorem evalC_add (l : N →ₗ[ℝ] ℝ) (x y : N) :
    evalC l (x+y) = evalC l x + evalC l y := by
  apply Complex.ext <;> simp [evalC, smul_add, add_comm]

private theorem evalC_c (l : N →ₗ[ℝ] ℝ) (z : ℂ) (x : N) :
    evalC l (c z • x) = z * evalC l x := by
  apply Complex.ext
  · change l (c 1 • (c z • x)) = z.re * l (d • x) - z.im * (-l (c I • x))
    rw [c_comp, one_mul, c_decompose z x, map_add, l.map_smul, l.map_smul]
    simp only [smul_eq_mul]
    ring
  · change -l (c I • (c z • x)) = z.re * (-l (c I • x)) + z.im * l (d • x)
    rw [c_comp, c_decompose (I*z) x, map_add, l.map_smul, l.map_smul]
    simp only [smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im]
    ring

private theorem evalC_top (l : N →ₗ[ℝ] ℝ) (x : N) : evalC l (e • x) = 0 := by
  apply Complex.ext <;> simp [evalC, bottom_top]

private theorem evalC_arrow (l : N →ₗ[ℝ] ℝ) (z : ℂ) (x : N) :
    evalC l (b z • x) = z * evalC l (b 1 • x) := by
  rw [← c_arrow, evalC_c]

private theorem evalC_mat (l : N →ₗ[ℝ] ℝ) (r : ℝ) (s t : ℂ) (x : N) :
    evalC l (mat r s t • x) = s * evalC l (b 1 • x) + t * evalC l x := by
  rw [← evalC_arrow, ← evalC_c, ← evalC_add,
    ← bottom_mat]
  rw [show d = c 1 from rfl, evalC_c, one_mul]

private def project (l : N →ₗ[ℝ] ℝ) (z : ℂ) : N →ₗ[A] M where
  toFun x := vec (z * evalC l (b 1 • x)) (z * evalC l x)
  map_add' x y := by
    apply vec_ext <;> simp [vec, smul_add, evalC_add, mul_add]
  map_smul' a x := by
    obtain ⟨r,s,t,rfl⟩ := mat_cases a
    apply vec_ext
    · change z * evalC l (b 1 • (mat r s t • x)) =
        (mat r s t • vec (z * evalC l (b 1 • x)) (z * evalC l x)) 0
      have hb : r • (b 1 • x) = c r • (b 1 • x) := by rw [c_real, c_arrow]
      rw [act_zero, arrow_mat, hb, evalC_c]
      change z * (↑r * evalC l (b 1 • x)) = ↑r * (z * evalC l (b 1 • x))
      ring
    · change z * evalC l (mat r s t • x) =
        (mat r s t • vec (z * evalC l (b 1 • x)) (z * evalC l x)) 1
      rw [act_one, evalC_mat]
      simp [vec]
      ring

private theorem project_apply (l : N →ₗ[ℝ] ℝ) (z : ℂ) (x : N) :
    project l z x = vec (z * evalC l (b 1 • x)) (z * evalC l x) := rfl


private theorem mat_act (r : ℝ) (s t : ℂ) (x : N) :
    mat r s t • x = r • (e • x) + b s • x + c t • x := by
  have h : mat r s t = (algebraMap ℝ A r) * e + b s + c t := by
    simp [mat_scalar, mat_mul, mat_add]
  rw [h, add_smul, add_smul, mul_smul, real_act]

private theorem e_fixed (x : N) : e • (e • x) = e • x := by
  rw [← mul_smul, mat_mul]
  simp

private theorem src_act (x : N) (hx : e • x = x) (r : ℝ) (s t : ℂ) :
    mat r s t • x = r • x + c s • (b 1 • x) := by
  have hh : c t • x = 0 := by rw [← hx, bottom_top]
  rw [mat_act, hx, hh, add_zero, c_arrow]

private theorem snk_act (y : N) (z : ℂ) (r : ℝ) (s t : ℂ) :
    mat r s t • (c z • y) = c (t*z) • y := by
  rw [mat_act, top_bottom, arrow_bottom, c_comp]
  simp

private theorem c_mul_real (z : ℂ) (r : ℝ) (x : N) :
    c (z * (r : ℂ)) • x = r • (c z • x) := by
  rw [mul_comm, ← c_comp, c_real, c_comp, one_mul]

private theorem c_add (z w : ℂ) (x : N) :
    c (z+w) • x = c z • x + c w • x := by
  rw [← add_smul, mat_add]
  simp

private theorem c_zero (x : N) : c 0 • x = 0 := by simp [mat_zero]

private def liftVia {B : Type} [AddCommGroup B] [Module A B] (w : B →ₗ[A] M)
    (x x' : N) (hx : e • x = x) (hx' : e • x' = x')
    (h : ∀ v, (w v 0).im = 0 ∨ b 1 • x' = c I • (b 1 • x)) : B →ₗ[A] N where
  toFun v := (w v 0).re • x + (w v 0).im • x' + c (w v 1) • (b 1 • x)
  map_add' v u := by
    simp only [map_add, Pi.add_apply, Complex.add_re, Complex.add_im, add_smul, c_add]
    abel
  map_smul' a v := by
    obtain ⟨r,s,t,rfl⟩ := mat_cases a
    change (w (mat r s t • v) 0).re • x + (w (mat r s t • v) 0).im • x' +
      c (w (mat r s t • v) 1) • (b 1 • x) =
      act (mat r s t) ((w v 0).re • x + (w v 0).im • x' + c (w v 1) • (b 1 • x))
    rw [w.map_smul, act_zero, act_one, map_add, map_add, map_smul, map_smul]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, act_apply]
    rw [src_act x hx r s t, src_act x' hx' r s t, snk_act _ _ r s t, c_add]
    have hc : c (s * w v 0) • (b 1 • x) =
        (w v 0).re • (c s • (b 1 • x)) + (w v 0).im • (c s • (b 1 • x')) := by
      conv_lhs => rw [← Complex.re_add_im (w v 0), mul_add, c_add, c_mul_real]
      rcases h v with hz | heq
      · simp [hz, c_zero]
      · rw [heq, c_comp]
        rw [show s * ((↑(w v 0).im : ℂ) * I) = (s*I) * ↑(w v 0).im by ring, c_mul_real]
    rw [hc]
    simp only [smul_add, ← mul_smul]
    rw [mul_comm r (w v 0).re, mul_comm r (w v 0).im]
    abel

private def sourceProj (l : N →ₗ[ℝ] ℝ) : N →ₗ[A] U where
  toFun v := l (e • v)
  map_add' v w := by rw [smul_add, map_add]
  map_smul' a v := by
    obtain ⟨r,s,t,rfl⟩ := mat_cases a
    change l (e • (mat r s t • v)) = mat r s t • l (e • v)
    rw [top_mat, l.map_smul, row_act, smul_eq_mul]

private def sourceLift (x : N) (hx : e • x = x) (ht : b 1 • x = 0) : U →ₗ[A] N where
  toFun r := r • x
  map_add' r r' := add_smul r r' x
  map_smul' a r := by
    obtain ⟨t,s,w,rfl⟩ := mat_cases a
    change (mat t s w • r) • x = act (mat t s w) (r • x)
    rw [row_act, map_smul, act_apply, src_act x hx, ht, smul_zero, add_zero, mul_smul, smul_comm]

private def sinkLift (y : N) : V →ₗ[A] N where
  toFun v := c (v.val 1) • y
  map_add' v w := by
    change c (v.val 1 + w.val 1) • y = _
    rw [c_add]
  map_smul' a v := by
    obtain ⟨r,s,t,rfl⟩ := mat_cases a
    change c ((mat r s t • v.val) 1) • y = mat r s t • (c (v.val 1) • y)
    have h : v.val 0 = 0 := v.property
    simp [act_one, h, snk_act]

private theorem eval_on_bottom (l : N →ₗ[ℝ] ℝ) (y : N) (hy : d • y = y) (hl : l y = 1) :
    evalC l y ≠ 0 := by
  intro h
  have h0 := congrArg Complex.re h
  simp [evalC, hy, hl] at h0

private theorem fixed_arrow (x : N) : d • (b 1 • x) = b 1 • x := by
  rw [c_arrow]

private theorem normalized_eval (l : N →ₗ[ℝ] ℝ) (y : N) (hy : d • y = y)
    (hl : l y = 1) : (evalC l y)⁻¹ * evalC l y = 1 :=
  inv_mul_cancel₀ (eval_on_bottom l y hy hl)

set_option synthInstance.maxHeartbeats 120000 in
private theorem retractions [Nontrivial N] :
    (∃ i : U →ₗ[A] N, ∃ p : N →ₗ[A] U, Function.LeftInverse p i) ∨
    (∃ i : V →ₗ[A] N, ∃ p : N →ₗ[A] V, Function.LeftInverse p i) ∨
    (∃ i : P →ₗ[A] N, ∃ p : N →ₗ[A] P, Function.LeftInverse p i) ∨
    (∃ i : M →ₗ[A] N, ∃ p : N →ₗ[A] M, Function.LeftInverse p i) := by
  classical
  by_cases hker : ∃ x : N, e • x = x ∧ x ≠ 0 ∧ b 1 • x = 0
  · obtain ⟨x,hx,hne,ht⟩ := hker
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ hne
    left
    refine ⟨sourceLift x hx ht, sourceProj l, ?_⟩
    intro r
    change l (act e (r • x)) = r
    rw [map_smul, act_apply, hx, map_smul, hl, smul_eq_mul, mul_one]
  · right
    by_cases hzero : ∀ x : N, b 1 • x = 0
    · left
      obtain ⟨y,hy'⟩ := exists_ne (0 : N)
      have he : e • y = 0 := by
        by_contra hn
        exact hker ⟨e • y, e_fixed y, hn, hzero _⟩
      have hy : d • y = y := by simpa [he] using act_add y
      obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ hy'
      let z := (evalC l y)⁻¹
      let out : N →ₗ[A] V := (project l z).codRestrict V (fun x => by
        change (project l z x) 0 = 0
        simp [project_apply, vec, evalC_zero, hzero])
      refine ⟨sinkLift y, out, ?_⟩
      intro v
      apply Subtype.ext
      apply vec_ext
      · have h : v.val 0 = 0 := v.property
        have hh : (out (sinkLift y v)).val 0 = 0 := (out (sinkLift y v)).property
        exact hh.trans h.symm
      · change z * evalC l (c (v.val 1) • y) = v.val 1
        rw [evalC_c, mul_left_comm, normalized_eval l y hy hl, mul_one]
    · right
      push Not at hzero
      by_cases hpair : ∃ x x' : N, b 1 • x ≠ 0 ∧ b 1 • x' = c I • (b 1 • x)
      · right
        obtain ⟨x₀,x₁,hy,hj⟩ := hpair
        let x := e • x₀
        let x' := e • x₁
        let y := b 1 • x
        have hy' : y ≠ 0 := by simpa [y, x, arrow_top] using hy
        have hj' : b 1 • x' = c I • y := by simpa [y, x, x', arrow_top] using hj
        obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ hy'
        let z := (evalC l y)⁻¹
        have hn : z * evalC l y = 1 := normalized_eval l y (fixed_arrow x) hl
        let i : M →ₗ[A] N := liftVia LinearMap.id x x' (e_fixed _) (e_fixed _)
          (fun _ => Or.inr hj')
        let p := project l z
        refine ⟨i,p,?_⟩
        have h1 : p (i (vec 1 0)) = vec 1 0 := by
          have hh : i (vec 1 0) = x := by
            simp [i, liftVia, vec, c_zero]
          rw [hh]
          apply vec_ext
          · exact hn
          · change z * evalC l (e • x₀) = 0
            rw [evalC_top, mul_zero]
        have hI : p (i (vec I 0)) = vec I 0 := by
          have hh : i (vec I 0) = x' := by
            simp [i, liftVia, vec, c_zero]
          rw [hh]
          apply vec_ext
          · change z * evalC l (b 1 • x') = I
            rw [hj', evalC_c, mul_left_comm, hn, mul_one]
          · change z * evalC l (e • x₁) = 0
            rw [evalC_top, mul_zero]
        intro v
        obtain ⟨⟨a,b'⟩,hab⟩ := mSurj v
        simp only [LinearMap.coprod_apply, cyc_apply] at hab
        rw [← hab, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, hI]
      · left
        obtain ⟨x₀,hx₀⟩ := hzero
        let x := e • x₀
        let y := b 1 • x
        have hy : y ≠ 0 := by simpa [y, x, arrow_top] using hx₀
        let D : Submodule ℝ N := LinearMap.range (act (b I))
        have hd : y ∉ D := by
          rintro ⟨w,hw⟩
          change b I • w = b 1 • x at hw
          have hw' : b 1 • w ≠ 0 := by
            intro h
            apply hy
            change b 1 • x = 0
            rw [← hw, ← c_arrow, h, smul_zero]
          exact hpair ⟨w,x,hw', by rw [c_arrow, hw]⟩
        obtain ⟨l₀,hl₀,hvan⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hd inferInstance
        let l : N →ₗ[ℝ] ℝ := (l₀ y)⁻¹ • l₀
        have hly : l y = 1 := by simpa [l] using inv_mul_cancel₀ hl₀
        have hz (w : N) : l (b I • w) = 0 := by
          have hm : l₀ (b I • w) ∈ D.map l₀ :=
            ⟨_, LinearMap.mem_range_self (act (b I)) w, rfl⟩
          rw [hvan, Submodule.mem_bot] at hm
          simp [l,hm]
        let out : N →ₗ[A] P := (project l 1).codRestrict P (fun w => by
          change ((project l 1 w) 0).im = 0
          simp [project_apply, vec, evalC, c_arrow, hz])
        let inc : P →ₗ[A] N := liftVia (B := ↥P) P.subtype x 0 (e_fixed _) (smul_zero _)
          (fun (w : ↥P) => Or.inl w.property)
        have hep : out (inc pgen) = pgen := by
          have hie : inc pgen = x := by simp [inc, liftVia, pgen, vec, c_zero]
          rw [hie]
          apply Subtype.ext
          apply vec_ext
          · change 1 * evalC l y = 1
            apply Complex.ext <;>
              simp [evalC, y, hly, c_arrow, hz]
          · change 1 * evalC l (e • x₀) = 0
            rw [evalC_top, mul_zero]
        refine ⟨inc,out,?_⟩
        intro v
        obtain ⟨a,ha⟩ := pSurj v
        rw [cyc_apply] at ha
        rw [← ha, inc.map_smul, out.map_smul, hep]

end ArbitraryModule

private theorem bottomIn {W : Submodule A M} {v : M} (hv : v ∈ W) (hne : v 0 ≠ 0)
    (w : ℂ) : vec 0 w ∈ W := by
  have hh : b (w / v 0) • v = vec 0 w := by
    apply vec_ext
    · simp [act_zero, vec]
    · simp [act_one, vec, div_mul_cancel₀ _ hne]
  rw [← hh]
  exact W.smul_mem _ hv

private theorem nontrivialV : Nontrivial V := by
  apply nontrivial_of_ne vgen 0
  intro h
  have h1 := congrArg (fun x : V => x.val 1) h
  change (1 : ℂ) = 0 at h1
  exact one_ne_zero h1

private theorem nontrivialP : Nontrivial P := by
  apply nontrivial_of_ne pgen 0
  intro h
  have h1 := congrArg (fun x : P => x.val 0) h
  change (1 : ℂ) = 0 at h1
  exact one_ne_zero h1

private theorem mIndecomposable : OMA.S_mo_509079.IsIndecomposable A M := by
  refine ⟨inferInstance, ?_⟩
  intro X Y hXY htop
  have hmem : vec 1 0 ∈ X ⊔ Y := by rw [htop]; exact Submodule.mem_top
  obtain ⟨x,hx,y,hy,h⟩ := Submodule.mem_sup.mp hmem
  have sum : x 0 + y 0 = 1 := congrArg (fun v : M => v 0) h
  have zeroOther (D E : Submodule A M) (hd : Disjoint D E) (v : M)
      (hv : v ∈ D) (hn : v 0 ≠ 0) : E = ⊥ := by
    apply (Submodule.eq_bot_iff E).mpr
    intro w hw
    have h0 : w 0 = 0 := by
      by_contra hne
      have hh : vec 0 1 ∈ D ⊓ E := ⟨bottomIn hv hn 1, bottomIn hw hne 1⟩
      rw [hd.eq_bot, Submodule.mem_bot] at hh
      exact one_ne_zero (congrArg (fun z : M => z 1) hh)
    have heq : vec 0 (w 1) = w := h0 ▸ vec_eta w
    have hh : w ∈ D ⊓ E := ⟨heq ▸ bottomIn hv hn (w 1), hw⟩
    simpa [hd.eq_bot] using hh
  by_cases h0 : x 0 = 0
  · left
    apply zeroOther Y X hXY.symm y hy
    rw [h0, zero_add] at sum
    rw [sum]
    exact one_ne_zero
  · exact Or.inr (zeroOther X Y hXY x hx h0)

private def imaginary : M →ₗ[A] U where
  toFun x := (x 0).im
  map_add' x y := by simp
  map_smul' a x := by
    obtain ⟨r,s,t,rfl⟩ := mat_cases a
    simp [act_zero, row_act, Complex.mul_im]

private def realPart : M →ₗ[A] U where
  toFun x := (x 0).re
  map_add' x y := by simp
  map_smul' a x := by
    obtain ⟨r,s,t,rfl⟩ := mat_cases a
    simp [act_zero, row_act, Complex.mul_re]

private theorem line_coatom (f : M →ₗ[A] U) (hf : ∃ v, f v = 1) :
    IsCoatom (LinearMap.ker f) := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨v,hv⟩ := hf
    have hh : v ∈ f.ker := h ▸ Submodule.mem_top
    exact one_ne_zero (hv.symm.trans (LinearMap.mem_ker.mp hh))
  · intro T hT
    rw [Submodule.eq_top_iff']
    intro v
    obtain ⟨w,hw,hnw⟩ := SetLike.exists_of_lt hT
    have hn : f w ≠ 0 := fun he => hnw (LinearMap.mem_ker.mpr he)
    let a := mat (f v / f w) 0 0
    have hker : v - a • w ∈ f.ker := by
      rw [LinearMap.mem_ker, map_sub, f.map_smul]
      change f v - mat (f v / f w) 0 0 • f w = 0
      rw [row_act, div_mul_cancel₀ _ hn, sub_self]
    have hh := T.add_mem (hT.le hker) (T.smul_mem a hw)
    simpa only [sub_add_cancel] using hh

private theorem mNonlocal : ¬ OMA.S_mo_509079.IsLocalModule A M := by
  rintro ⟨W,_,huniq⟩
  have hi : IsCoatom imaginary.ker := line_coatom imaginary ⟨vec I 0, rfl⟩
  have hr : IsCoatom realPart.ker := line_coatom realPart ⟨vec 1 0, rfl⟩
  have he := (huniq _ hi).trans (huniq _ hr).symm
  have h1 : vec 1 0 ∈ imaginary.ker := by
    rw [LinearMap.mem_ker]
    exact Complex.one_im
  rw [he, LinearMap.mem_ker] at h1
  exact one_ne_zero (show (1 : ℝ) = 0 from h1)

private def scale (z : ℂ) : M →ₗ[A] M where
  toFun v := fun j => z * v j
  map_add' x y := by funext j; simp [mul_add]
  map_smul' a v := by
    obtain ⟨r,s,t,rfl⟩ := mat_cases a
    apply vec_ext
    · change z * (mat r s t • v) 0 = (mat r s t • (fun j => z * v j)) 0
      rw [act_zero, act_zero]
      ring
    · change z * (mat r s t • v) 1 = (mat r s t • (fun j => z * v j)) 1
      rw [act_one, act_one]
      ring

private theorem inFac_of_nonzero {X : Type} [AddCommGroup X] [Module A X]
    (g : X →ₗ[A] M) (u : X) (h : g u 0 ≠ 0) :
    OMA.S_mo_509079.InFac A X M := by
  let f : (Fin 2 → X) →ₗ[A] M :=
    g.comp (LinearMap.proj 0) + (scale I).comp (g.comp (LinearMap.proj 1))
  refine ⟨2, by decide, f, ?_⟩
  intro v
  let z := v 0 / g u 0
  let a := mat z.re (v 1 / g u 0) 0
  let a' := mat z.im 0 0
  refine ⟨![a • u, a' • u], ?_⟩
  change g (a • u) + scale I (g (a' • u)) = v
  rw [g.map_smul, g.map_smul]
  apply vec_ext
  · change (a • g u) 0 + I * (a' • g u) 0 = v 0
    dsimp only [a, a']
    rw [act_zero, act_zero]
    calc
      (z.re : ℂ) * g u 0 + I * (↑z.im * g u 0) =
          ((z.re : ℂ) + ↑z.im * I) * g u 0 := by ring
      _ = v 0 := by rw [Complex.re_add_im, div_mul_cancel₀ _ h]
  · change (a • g u) 1 + I * (a' • g u) 1 = v 1
    simp [a, a', act_one, div_mul_cancel₀ _ h]

private theorem mFacPrime : OMA.S_mo_509079.IsFacPrime A M := by
  intro X _ _ Y _ _ h
  obtain ⟨n,_,F,hF⟩ := h
  obtain ⟨v,hv⟩ := hF (vec 1 0)
  have sum : (∑ j : Fin n, F (Pi.single j (v j)) 0) = 1 := by
    rw [← Finset.sum_apply, ← map_sum, LinearMap.sum_single_apply, hv]
    rfl
  obtain ⟨j,hj⟩ : ∃ j : Fin n, F (Pi.single j (v j)) 0 ≠ 0 := by
    by_contra! hz
    simp [hz] at sum
  let u : (X × Y) →ₗ[A] M := F.comp (LinearMap.single A (fun _ : Fin n => X × Y) j)
  have hu : u (v j) 0 ≠ 0 := hj
  have split : u (((v j).1, (0 : Y)) + ((0 : X), (v j).2)) 0 = u (v j) 0 := by simp
  by_cases hx : u ((v j).1, (0 : Y)) 0 = 0
  · right
    apply inFac_of_nonzero (u.comp (LinearMap.inr A X Y)) (v j).2
    simpa [map_add, hx] using (show u ((0 : X), (v j).2) 0 ≠ 0 from by
      rw [← split, map_add, Pi.add_apply, hx, zero_add] at hu
      exact hu)
  · exact Or.inl (inFac_of_nonzero (u.comp (LinearMap.inl A X Y)) (v j).1 hx)

private theorem retract_equiv {X N : Type} [AddCommGroup X] [Module A X] [Nontrivial X]
    [AddCommGroup N] [Module A N] (hN : OMA.S_mo_509079.IsIndecomposable A N)
    (i : X →ₗ[A] N) (p : N →ₗ[A] X) (h : Function.LeftInverse p i) : Nonempty (N ≃ₗ[A] X) := by
  have hs : i.range ⊔ p.ker = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    exact Submodule.mem_sup.mpr ⟨i (p v), LinearMap.mem_range_self i _, v - i (p v),
      by rw [LinearMap.mem_ker, map_sub, h, sub_self], by abel⟩
  have hd : Disjoint i.range p.ker := by
    rw [disjoint_iff_inf_le]
    intro v hv
    obtain ⟨w,rfl⟩ := hv.1
    have hw := LinearMap.mem_ker.mp hv.2
    rw [h] at hw
    simp [hw]
  have hne : i.range ≠ ⊥ := by
    intro he
    obtain ⟨x,hx⟩ := exists_ne (0 : X)
    have hh := LinearMap.mem_range_self i x
    rw [he,Submodule.mem_bot] at hh
    exact hx (h.injective (by simpa using hh))
  have hk := (hN.2 i.range p.ker hd hs).resolve_left hne
  exact ⟨LinearEquiv.ofBijective p ⟨LinearMap.ker_eq_bot.mp hk, h.surjective⟩⟩

private def repType : Fin 4 → Type :=
  Fin.cases U (Fin.cases (↥V) (Fin.cases (↥P) (fun _ => M)))

private def addU : AddCommGroup U := inferInstance
private def addV : AddCommGroup (↥V) := inferInstance
private def addP : AddCommGroup (↥P) := inferInstance
private def addM : AddCommGroup M := inferInstance

private def repGroup : ∀ i, AddCommGroup (repType i) := by
  intro i
  refine Fin.cases (motive := fun i => AddCommGroup (repType i)) addU ?_ i
  intro j
  refine Fin.cases (motive := fun j => AddCommGroup (repType j.succ)) addV ?_ j
  intro k
  exact Fin.cases (motive := fun k => AddCommGroup (repType k.succ.succ)) addP (fun _ => addM) k

private def repModule : ∀ i, @Module A (repType i) _ (repGroup i).toAddCommMonoid := by
  intro i
  refine Fin.cases (motive := fun i => @Module A (repType i) _ (repGroup i).toAddCommMonoid)
    moduleU ?_ i
  intro j
  refine Fin.cases (motive := fun j => @Module A (repType j.succ) _ (repGroup j.succ).toAddCommMonoid)
    V.module ?_ j
  intro k
  exact Fin.cases (motive := fun k => @Module A (repType k.succ.succ) _ (repGroup k.succ.succ).toAddCommMonoid)
    P.module (fun _ => moduleM) k

private theorem repFinite : OMA.S_mo_509079.IsRepFinite A := by
  refine ⟨4,repType,repGroup,repModule,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact uFinite
    refine Fin.cases ?_ (fun j => ?_) j
    · exact vFinite
    refine Fin.cases ?_ (fun _ => ?_) j
    · exact pFinite
    · exact mFinite
  · intro N _ _ _ hN
    letI : Nontrivial N := hN.1
    letI : Nontrivial V := nontrivialV
    letI : Nontrivial P := nontrivialP
    rcases retractions (N := N) with ⟨i,p,h⟩ | ⟨i,p,h⟩ | ⟨i,p,h⟩ | ⟨i,p,h⟩
    · exact ⟨0, retract_equiv (X := U) hN i p h⟩
    · exact ⟨1, retract_equiv (X := ↥V) hN i p h⟩
    · exact ⟨2, retract_equiv (X := ↥P) hN i p h⟩
    · exact ⟨3, retract_equiv (X := M) hN i p h⟩

end
end OMA.P_mo_509079

open OMA.P_mo_509079 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509079.main) := by
  intro h
  letI : Module A M := moduleM
  letI : Module.Finite A M := mFinite
  exact mNonlocal (h ℝ A repFinite M mIndecomposable mFacPrime)
