import OMAStatements.S_mo_317049
import Mathlib

open Set Real OMA.S_mo_317049
open scoped MatrixGroups UpperHalfPlane ComplexConjugate

noncomputable section

namespace OMA.P_mo_317049

-- Twice the usual hyperbolic distance on the upper half-plane.
def Plane.{u} : Type u := ULift.{u} ℍ

def toPlane (z : ℍ) : Plane := ULift.up z

def fromPlane (z : Plane) : ℍ := ULift.down z

instance : MetricSpace Plane where
  dist x y := 2 * dist (fromPlane x) (fromPlane y)
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    linarith [dist_triangle (fromPlane x) (fromPlane y) (fromPlane z)]
  eq_of_dist_eq_zero {x y} h := by
    apply ULift.ext
    exact dist_eq_zero.mp (show dist (fromPlane x) (fromPlane y) = 0 by linarith)

lemma plane_dist (x y : Plane) : dist x y = 2 * dist (fromPlane x) (fromPlane y) := rfl

@[simp] lemma from_to (z : ℍ) : fromPlane (toPlane z) = z := rfl

@[simp] lemma to_from (z : Plane) : toPlane (fromPlane z) = z := rfl

lemma lifted_dist (x y : ℍ) : dist (toPlane x : Plane) (toPlane y) = 2 * dist x y := rfl

def pt (a u : ℝ) : ℍ := ⟨⟨a, exp u⟩, exp_pos u⟩

@[simp] lemma pt_re (a u : ℝ) : (pt a u).re = a := rfl
@[simp] lemma pt_im (a u : ℝ) : (pt a u).im = exp u := rfl

lemma pt_vert (a : ℝ) : Isometry (pt a) := UpperHalfPlane.isometry_vertical_line a

def invAt (a : ℝ) (z : ℍ) : ℍ := ModularGroup.S • ((-a) +ᵥ z)

lemma invAt_iso (a : ℝ) : Isometry (invAt a) := by
  have hS : Isometry (fun z : ℍ => ModularGroup.S • z : ℍ → ℍ) :=
    Isometry.of_dist_eq fun x y => by
      have h₁ : 0 ≤ x.im * y.im := by positivity
      have h₂ : ‖(x * y : ℂ)‖ ≠ 0 := by simp [x.ne_zero, y.ne_zero]
      simp_rw [UpperHalfPlane.modular_S_smul, inv_neg, UpperHalfPlane.dist_eq, dist_neg_neg,
        dist_inv_inv₀ x.ne_zero y.ne_zero, UpperHalfPlane.mk_im, Complex.neg_im, Complex.inv_im,
        UpperHalfPlane.coe_im, neg_div, neg_neg, div_mul_div_comm, ← Complex.normSq_mul,
        Real.sqrt_div h₁, ← Complex.norm_def, mul_div (2 : ℝ)]
      rw [div_div_div_comm, ← norm_mul, div_self h₂, div_one]
  exact hS.comp (UpperHalfPlane.isometry_real_vadd (-a))

lemma invAt_re (a : ℝ) (z : ℍ) :
    (invAt a z).re = (a - z.re) / ((a - z.re)^2 + z.im^2) := by
  rw [invAt, UpperHalfPlane.modular_S_smul]
  simp only [UpperHalfPlane.mk_re, Complex.inv_re, Complex.neg_re, Complex.normSq_apply,
    UpperHalfPlane.coe_vadd, Complex.add_re, Complex.add_im, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    zero_add]
  ring

-- Invert at an endpoint of the circle through the two points centered on the real axis.
lemma verticalize (x y : ℍ) : ∃ f : ℍ → ℍ, Isometry f ∧ Function.Surjective f ∧
    (f x).re = (f y).re := by
  by_cases h : x.re = y.re
  · exact ⟨id, Isometry.of_dist_eq (fun _ _ => rfl), Function.surjective_id, h⟩
  let c := ((y.re)^2 + (y.im)^2 - (x.re)^2 - (x.im)^2) / (2 * (y.re - x.re))
  have hc : (x.re - c)^2 + x.im^2 = (y.re - c)^2 + y.im^2 := by
    have hc' : c * (2 * (y.re - x.re)) = y.re^2 + y.im^2 - x.re^2 - x.im^2 :=
      div_mul_cancel₀ _ (by exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr (fun e => h e.symm)))
    linear_combination hc'
  let r := √((x.re - c)^2 + x.im^2)
  have hxp := x.im_pos
  have hyp := y.im_pos
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hxr : r^2 = (x.re - c)^2 + x.im^2 := Real.sq_sqrt (by positivity)
  have hyr : r^2 = (y.re - c)^2 + y.im^2 := hxr.trans hc
  let a := c + r
  refine ⟨invAt a, invAt_iso a, ?_, ?_⟩
  · intro z
    refine ⟨a +ᵥ (ModularGroup.S⁻¹ • z), ?_⟩
    simp [invAt, ← add_vadd]
  · rw [invAt_re, invAt_re]
    have hx : (a - x.re)^2 + x.im^2 = (a - x.re) * (2*r) := by
      dsimp only [a]
      linear_combination -hxr
    have hy : (a - y.re)^2 + y.im^2 = (a - y.re) * (2*r) := by
      dsimp only [a]
      linear_combination -hyr
    have hx' : a - x.re ≠ 0 := by
      intro he
      rw [he] at hx
      nlinarith
    have hy' : a - y.re ≠ 0 := by
      intro he
      rw [he] at hy
      nlinarith
    rw [hx, hy]
    field_simp [hx', hy', hr.ne']

lemma pt_coords (z : ℍ) : pt z.re (log z.im) = z := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [pt, Real.exp_log z.im_pos]

lemma plane_geodesic : ∀ x y : Plane, ∃ p : ℝ → Plane,
    p 0 = x ∧ p (dist x y) = y ∧
      ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y),
        dist (p s) (p t) = |s - t| := by
  intro x y
  let x' := fromPlane x
  let y' := fromPlane y
  obtain ⟨f, hf, hsurj, hre⟩ := verticalize x' y'
  let g := Function.surjInv hsurj
  have hfg := Function.rightInverse_surjInv hsurj
  have hg : Isometry g := Isometry.of_dist_eq fun a b => by
    rw [← hf.dist_eq, hfg a, hfg b]
  let u := log (f x').im
  let v := log (f y').im
  let sign : ℝ := if u ≤ v then 1 else -1
  have hs : |sign| = 1 := by dsimp [sign]; split <;> norm_num
  have hxy : dist x y = 2 * |v - u| := by
    rw [plane_dist, ← hf.dist_eq, UpperHalfPlane.dist_of_re_eq hre, Real.dist_eq, abs_sub_comm]
  refine ⟨fun t => toPlane (g (pt (f x').re (u + sign * t / 2))), ?_, ?_, ?_⟩
  · have hx : g (pt (f x').re (u + sign * 0 / 2)) = fromPlane x := by
      simp only [mul_zero, zero_div, add_zero]
      rw [pt_coords]
      exact hf.injective (hfg _)
    apply ULift.ext
    exact hx
  · have hy : g (pt (f x').re (u + sign * dist x y / 2)) = fromPlane y := by
      have hu : u + sign * dist x y / 2 = v := by
        rw [hxy]
        dsimp only [sign]
        split_ifs with h
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]
          ring
        · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
          ring
      rw [hu, hre, pt_coords]
      exact hf.injective (hfg _)
    apply ULift.ext
    exact hy
  · intro s _ t _
    rw [lifted_dist, hg.dist_eq, (pt_vert _).dist_eq, Real.dist_eq]
    rw [show u + sign * s / 2 - (u + sign * t / 2) = sign * (s - t) / 2 by ring,
      abs_div, abs_mul, hs, one_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    ring

def reflected (z w : ℍ) : ℝ := dist (z : ℂ) (conj (w : ℂ))

def edge (z w : ℍ) : ℝ := dist (z : ℂ) (w : ℂ) + reflected z w

lemma reflected_ge (z w : ℍ) : dist (z : ℂ) (w : ℂ) ≤ reflected z w := by
  have hz := z.im_pos
  have hw := w.im_pos
  apply le_of_sq_le_sq _ (by exact dist_nonneg)
  simp only [reflected, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  nlinarith

lemma reflected_le_edge (z w : ℍ) : reflected z w ≤ edge z w :=
  le_add_of_nonneg_left dist_nonneg

lemma edge_nonneg (z w : ℍ) : 0 ≤ edge z w := add_nonneg dist_nonneg dist_nonneg

lemma edge_exp (z w : ℍ) :
    edge z w = (2 * (√z.im * √w.im)) * exp (dist z w / 2) := by
  rw [UpperHalfPlane.exp_half_dist, Real.sqrt_mul z.im_pos.le]
  have h : 2 * (√z.im * √w.im) ≠ 0 := by positivity
  change edge z w = (2 * (√z.im * √w.im)) * (edge z w / (2 * (√z.im * √w.im)))
  field_simp

-- Euclidean Ptolemy applied to two points and two reflected points.
lemma edge_four (o x y z : ℍ) : edge x z * edge o y ≤
    4 * (edge x y * edge o z + edge o x * edge y z) := by
  have hp := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist
    (x : ℂ) (o : ℂ) (conj (z : ℂ)) (conj (y : ℂ))
  rw [Complex.dist_conj_conj, dist_comm (x : ℂ) (o : ℂ), dist_comm (z : ℂ) (y : ℂ)] at hp
  have hp' : reflected x z * reflected o y ≤
      dist (o : ℂ) (x : ℂ) * dist (y : ℂ) (z : ℂ) + reflected x y * reflected o z := by
    simpa only [reflected, mul_comm, add_comm] using hp
  calc
    edge x z * edge o y ≤ (2 * reflected x z) * (2 * reflected o y) := by
      have h (a b : ℍ) : edge a b ≤ 2 * reflected a b := by
        dsimp [edge]
        linarith [reflected_ge a b]
      exact mul_le_mul (h x z) (h o y) (edge_nonneg _ _)
        (mul_nonneg (by norm_num) dist_nonneg)
    _ = 4 * (reflected x z * reflected o y) := by ring
    _ ≤ _ := by
      gcongr
      apply hp'.trans
      have hd (a b : ℍ) : dist (a : ℂ) (b : ℂ) ≤ edge a b :=
        le_add_of_nonneg_right dist_nonneg
      have h₁ := mul_le_mul (hd o x) (hd y z) dist_nonneg (edge_nonneg o x)
      have h₂ := mul_le_mul (reflected_le_edge x y) (reflected_le_edge o z) dist_nonneg
        (edge_nonneg x y)
      linarith

lemma four_point (o x y z : ℍ) :
    dist x z + dist o y ≤ max (dist x y + dist o z) (dist o x + dist y z) + 16 := by
  have h := edge_four o x y z
  simp only [edge_exp] at h
  let k := 4 * √o.im * √x.im * √y.im * √z.im
  have hk : 0 < k := by dsimp [k]; positivity
  have he : k * exp ((dist x z + dist o y) / 2) ≤
      k * (4 * (exp ((dist x y + dist o z) / 2) + exp ((dist o x + dist y z) / 2))) := by
    simp only [add_div, exp_add]
    dsimp only [k]
    convert h using 1 <;> ring
  have he' := (mul_le_mul_iff_right₀ hk).mp he
  let m := max (dist x y + dist o z) (dist o x + dist y z)
  have h₁ : exp ((dist x y + dist o z)/2) ≤ exp (m/2) :=
    exp_le_exp.mpr (by dsimp [m]; gcongr; exact le_max_left _ _)
  have h₂ : exp ((dist o x + dist y z)/2) ≤ exp (m/2) :=
    exp_le_exp.mpr (by dsimp [m]; gcongr; exact le_max_right _ _)
  have h₃ : 8 ≤ exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have h₄ : exp ((dist x z + dist o y)/2) ≤ exp (m/2 + 8) := by
    rw [exp_add]
    exact he'.trans ((show _ ≤ exp (m/2) * 8 by linarith).trans
      (mul_le_mul_of_nonneg_left h₃ (exp_pos _).le))
  have hh := exp_le_exp.mp h₄
  dsimp [m] at hh
  linarith

lemma plane_hyperbolic : IsGromovHyperbolic Plane := by
  refine ⟨16, by norm_num, fun o x y z => ?_⟩
  simp only [gromovProduct, plane_dist]
  have h := four_point (fromPlane o) (fromPlane x) (fromPlane y) (fromPlane z)
  rcases le_total (dist (fromPlane x) (fromPlane y) + dist (fromPlane o) (fromPlane z))
      (dist (fromPlane o) (fromPlane x) + dist (fromPlane y) (fromPlane z)) with hle | hle
  · rw [max_eq_right hle] at h
    have hm := min_le_right
      ((2 * dist (fromPlane o) (fromPlane x) + 2 * dist (fromPlane o) (fromPlane y) -
        2 * dist (fromPlane x) (fromPlane y)) / 2)
      ((2 * dist (fromPlane o) (fromPlane y) + 2 * dist (fromPlane o) (fromPlane z) -
        2 * dist (fromPlane y) (fromPlane z)) / 2)
    linarith
  · rw [max_eq_left hle] at h
    have hm := min_le_left
      ((2 * dist (fromPlane o) (fromPlane x) + 2 * dist (fromPlane o) (fromPlane y) -
        2 * dist (fromPlane x) (fromPlane y)) / 2)
      ((2 * dist (fromPlane o) (fromPlane y) + 2 * dist (fromPlane o) (fromPlane z) -
        2 * dist (fromPlane y) (fromPlane z)) / 2)
    linarith

lemma horizontal (u a b : ℝ) :
    dist (toPlane (pt (a * exp u) u) : Plane) (toPlane (pt (b * exp u) u)) ≤
      2 * |a - b| := by
  rw [lifted_dist]
  have h := UpperHalfPlane.dist_le_dist_coe_div_sqrt (pt (a * exp u) u) (pt (b * exp u) u)
  rw [Complex.dist_of_im_eq (by rfl), UpperHalfPlane.coe_re, UpperHalfPlane.coe_re,
    pt_re, pt_re, pt_im, pt_im, Real.sqrt_mul_self (exp_pos u).le, Real.dist_eq,
    ← sub_mul, abs_mul, abs_of_pos (exp_pos u), mul_div_cancel_right₀ _ (exp_pos u).ne'] at h
  linarith

def ray (c u : ℝ) : ℍ := pt (c * exp u) u

lemma ray_dist_ordered (c u v : ℝ) (hc : 0 ≤ c) (huv : u ≤ v) :
    dist (toPlane (ray c u) : Plane) (toPlane (ray c v)) ≤ (2 * (1 + c)) * (v-u) := by
  have hv : c * exp (u - v) * exp v = c * exp u := by
    rw [mul_assoc, ← exp_add, sub_add_cancel]
  let z := pt (c * exp u) v
  have h₁ : dist (toPlane (ray c u) : Plane) (toPlane z) = 2 * (v-u) := by
    rw [lifted_dist]
    change 2 * dist (pt (c * exp u) u) (pt (c * exp u) v) = _
    rw [(pt_vert _).dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv)]
    ring
  have h₂ : dist (toPlane z : Plane) (toPlane (ray c v)) ≤ 2 * (c * (v-u)) := by
    have hd := horizontal v (c * exp (u-v)) c
    rw [hv] at hd
    change dist (toPlane z : Plane) (toPlane (ray c v)) ≤ _ at hd
    have he : exp (u-v) ≤ 1 := by rw [← exp_zero, exp_le_exp]; linarith
    have hAbs : |c * exp (u-v) - c| = c * -(exp (u-v) - 1) := by
      rw [show c * exp (u-v) - c = c * (exp (u-v) - 1) by ring,
        abs_mul, abs_of_nonneg hc, abs_of_nonpos (sub_nonpos.mpr he)]
    rw [hAbs] at hd
    apply hd.trans
    have hb : -(exp (u-v) - 1) ≤ v-u := by
      linarith [Real.add_one_le_exp (u-v)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hc) (by norm_num)
  calc
    _ ≤ dist (toPlane (ray c u) : Plane) (toPlane z) +
        dist (toPlane z : Plane) (toPlane (ray c v)) := dist_triangle _ _ _
    _ ≤ _ := by rw [h₁]; linarith

lemma ray_dist (c u v : ℝ) (hc : 0 ≤ c) :
    dist (toPlane (ray c u) : Plane) (toPlane (ray c v)) ≤ (2 * (1 + c)) * |u-v| := by
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
    exact ray_dist_ordered c u v hc huv
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact ray_dist_ordered c v u hc hvu

lemma lip_one_of_order {Y : Type*} [MetricSpace Y] {f : ℝ → Y}
    (h : ∀ s t : ℝ, s ≤ t → dist (f s) (f t) ≤ t-s) : LipschitzWith 1 f := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h s t hst
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h t s hts

def splice {Y : Type*} (b : ℝ) (f g : ℝ → Y) (t : ℝ) : Y :=
  if t ≤ b then f t else g t

lemma splice_lip {Y : Type*} [MetricSpace Y] {b : ℝ} {f g : ℝ → Y}
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) (he : f b = g b) :
    LipschitzWith 1 (splice b f g) := by
  apply lip_one_of_order
  intro s t hst
  have hle {a b : ℝ} {p : ℝ → Y} (hp : LipschitzWith 1 p) (hab : a ≤ b) :
      dist (p a) (p b) ≤ b-a := by
    simpa [Real.dist_eq, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
      using hp.dist_le_mul a b
  by_cases ht : t ≤ b
  · simpa [splice, ht, hst.trans ht] using hle hf hst
  by_cases hs : s ≤ b
  · simp only [splice, hs, ht, if_true, if_false]
    calc
      _ ≤ dist (f s) (f b) + dist (f b) (g t) := dist_triangle _ _ _
      _ ≤ _ := by
        have h₁ := hle hf hs
        have h₂ := hle hg (le_of_not_ge ht)
        rw [← he] at h₂
        linarith
  · simpa [splice, hs, ht] using hle hg hst

lemma axis_dist (L : ℝ) (hL : 0 ≤ L) :
    dist (toPlane (pt 0 0) : Plane) (toPlane (pt 0 L)) = 2 * L := by
  rw [lifted_dist, (pt_vert 0).dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hL]

lemma ray_weight (c L u : ℝ) (hc : 0 < c) (hu : 0 ≤ u) (hv : u ≤ L) :
    exp (-gromovProduct (toPlane (ray c u) : Plane) (toPlane (pt 0 0)) (toPlane (pt 0 L))) ≤
      2 / c^2 := by
  have hcosh : c^2 * exp u / 2 ≤ cosh (dist (ray c u) (pt 0 0)) := by
    rw [UpperHalfPlane.cosh_dist']
    simp only [ray, pt_re, pt_im, exp_zero, mul_one, sub_zero, one_pow]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (exp u)]
  have hce {d : ℝ} (hd : 0 ≤ d) : cosh d ≤ exp d := by
    rw [Real.cosh_eq]
    linarith [exp_le_exp.mpr (show -d ≤ d by linarith)]
  have h₁ := hcosh.trans (hce (dist_nonneg : 0 ≤ dist (ray c u) (pt 0 0)))
  have hd : L-u ≤ dist (ray c u) (pt 0 L) := by
    have h := UpperHalfPlane.dist_log_im_le (ray c u) (pt 0 L)
    simpa only [ray, pt_im, log_exp, Real.dist_eq, abs_sub_comm u L,
      abs_of_nonneg (sub_nonneg.mpr hv)] using h
  have h₂ := exp_le_exp.mpr hd
  have hgp : gromovProduct (toPlane (ray c u) : Plane) (toPlane (pt 0 0)) (toPlane (pt 0 L)) =
      dist (ray c u) (pt 0 0) + dist (ray c u) (pt 0 L) - L := by
    rw [gromovProduct, axis_dist L (hu.trans hv), lifted_dist, lifted_dist]
    ring
  have hprod := mul_le_mul h₁ h₂ (exp_pos _).le (exp_pos _).le
  have hprod' : c^2 / 2 ≤ exp (gromovProduct (toPlane (ray c u) : Plane)
      (toPlane (pt 0 0)) (toPlane (pt 0 L))) := by
    rw [hgp, exp_sub, exp_add, le_div_iff₀ (exp_pos L)]
    convert hprod using 1
    rw [show c^2 * exp u / 2 * exp (L-u) = (c^2 / 2) * (exp u * exp (L-u)) by ring,
      ← exp_add, show u + (L-u) = L by ring]
  rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith

lemma integrand_le_one {Y : Type*} [MetricSpace Y] (x y z : Y) :
    exp (-gromovProduct z x y) ≤ 1 := by
  rw [← exp_zero, exp_le_exp, gromovProduct]
  linarith [dist_triangle_left x y z]

lemma path_integral_bound {f : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, 0 ≤ f t ∧ f t ≤ C) :
    (∫ t in a..b, f t) ≤ C * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := a) (b := b)
    (C := C) (fun t ht => by
      have ht' : t ∈ Icc a b := by
        rw [Set.uIoc_of_le hab] at ht
        exact ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (hf t ht').1]
      exact (hf t ht').2)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h)

-- Travel horizontally to the ray, then along it, then horizontally back to the axis.
lemma detour_bound (c L : ℝ) (hc : 0 < c) (hL : 0 ≤ L) :
    weightedPathInf (toPlane (pt 0 0) : Plane) (toPlane (pt 0 L)) ≤
      4*c + (2 / c^2) * (2 * (1+c)) * L := by
  let K := 2 * (1+c)
  have hK : 0 < K := by dsimp [K]; positivity
  let b := 2*c
  let d := b + K * L
  let T := d + 2*c
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hd : b ≤ d := le_add_of_nonneg_right (mul_nonneg hK.le hL)
  have hT : d ≤ T := by dsimp [T]; linarith
  let start : ℝ → Plane := fun t => toPlane (pt (t/2 * exp 0) 0)
  let mid : ℝ → Plane := fun t => toPlane (ray c ((t-b)/K))
  let finish : ℝ → Plane := fun t => toPlane (pt ((c - (t-d)/2) * exp L) L)
  have hstart : LipschitzWith 1 start := by
    apply lip_one_of_order
    intro s t hst
    have h := horizontal 0 (s/2) (t/2)
    change dist (start s) (start t) ≤ _ at h
    rw [abs_of_nonpos (by linarith : s/2 - t/2 ≤ 0)] at h
    linarith
  have hmid : LipschitzWith 1 mid := by
    apply lip_one_of_order
    intro s t hst
    have h := ray_dist c ((s-b)/K) ((t-b)/K) hc.le
    change dist (mid s) (mid t) ≤ K * _ at h
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hK,
      abs_of_nonpos (sub_nonpos.mpr hst)] at h
    rwa [mul_div_cancel₀ _ hK.ne', neg_sub] at h
  have hfinish : LipschitzWith 1 finish := by
    apply lip_one_of_order
    intro s t hst
    have h := horizontal L (c-(s-d)/2) (c-(t-d)/2)
    change dist (finish s) (finish t) ≤ _ at h
    rw [abs_of_nonneg (by linarith : 0 ≤ c-(s-d)/2 - (c-(t-d)/2))] at h
    linarith
  have hjoin₁ : start b = mid b := by
    have he : b/2 = c := by dsimp [b]; ring
    simp [start, mid, ray, he]
  have hjoin₂ : mid d = finish d := by
    have he : (d-b)/K = L := by dsimp only [d]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hK.ne']
    simp [mid, finish, ray, he]
  let p := splice d (splice b start mid) finish
  have hpd : splice b start mid d = finish d := by
    rcases eq_or_lt_of_le hd with h | h
    · simpa only [← h, splice, le_rfl, if_true, hjoin₁] using hjoin₂
    · simpa [splice, not_le.mpr h] using hjoin₂
  have hp : LipschitzWith 1 p := splice_lip (splice_lip hstart hmid hjoin₁) hfinish hpd
  let x : Plane := toPlane (pt 0 0)
  let y : Plane := toPlane (pt 0 L)
  let f : ℝ → ℝ := fun t => exp (-gromovProduct (p t) x y)
  have h0 : p 0 = x := by simp [p, splice, start, x, hb, hb.trans hd]
  have h1 : p T = y := by
    have hdt : ¬ T ≤ d := by dsimp [T]; linarith
    have he : c - (T-d)/2 = 0 := by dsimp [T]; ring
    simp [p, splice, hdt, y, finish, he]
  have hf : Continuous f := by
    unfold f gromovProduct
    exact (((hp.continuous.dist continuous_const).add (hp.continuous.dist continuous_const)).sub
      continuous_const |>.div_const 2 |>.neg).rexp
  have hfa : (∫ t in (0 : ℝ)..b, f t) ≤ b := by
    simpa using path_integral_bound hb (C := 1) (f := f)
      (fun t _ => ⟨(exp_pos _).le, integrand_le_one _ _ _⟩)
  have hfb : (∫ t in b..d, f t) ≤ (2/c^2) * (d-b) := by
    apply path_integral_bound hd
    intro t ht
    have hpt : p t = mid t := by
      simp only [p, splice, ht.2, if_true]
      rcases eq_or_lt_of_le ht.1 with h | h
      · simp [← h, hjoin₁]
      · simp [not_le.mpr h]
    have ht₁ : 0 ≤ (t-b)/K := div_nonneg (sub_nonneg.mpr ht.1) hK.le
    have ht₂ : (t-b)/K ≤ L := by
      apply (div_le_iff₀ hK).2
      dsimp [d] at ht
      linarith [ht.2]
    exact ⟨(exp_pos _).le, by
      simpa only [f, hpt, mid, x, y] using ray_weight c L ((t-b)/K) hc ht₁ ht₂⟩
  have hfc : (∫ t in d..T, f t) ≤ T-d := by
    simpa using path_integral_bound hT (C := 1) (f := f)
      (fun t _ => ⟨(exp_pos _).le, integrand_le_one _ _ _⟩)
  have hsum : (∫ t in (0 : ℝ)..T, f t) ≤ 4*c + (2/c^2) * K * L := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 d) (hf.intervalIntegrable d T),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 b) (hf.intervalIntegrable b d)]
    dsimp only [T, d, b] at hfa hfb hfc ⊢
    rw [show 2 * c + K * L - 2 * c = K * L by ring] at hfb
    linarith
  change weightedPathInf x y ≤ _
  apply le_trans ?_ hsum
  unfold weightedPathInf
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨s, q, hs, _, _, _, rfl⟩
    exact intervalIntegral.integral_nonneg_of_forall hs (fun _ => (exp_pos _).le)
  · exact ⟨T, p, hb.trans (hd.trans hT), h0, h1, hp.lipschitzOnWith, rfl⟩

end OMA.P_mo_317049

open OMA.P_mo_317049

theorem OMA.solution : type_of% @OMA.S_mo_317049.main := by
  intro h
  obtain ⟨A, B, hA, hB, hbound⟩ := h Plane plane_geodesic plane_hyperbolic
  let c := 1 + 8/A
  have hc₁ : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hc : 0 < c := by linarith
  have hAc : 8 ≤ A*c := by
    have he : A*c = A+8 := by dsimp [c]; field_simp
    linarith
  have hcoef : (2/c^2) * (2*(1+c)) ≤ A := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hAc hc.le]
  let L := (B+4*c+1)/A
  have hL : 0 < L := by dsimp [L]; positivity
  have hAL : A*L = B+4*c+1 := by dsimp [L]; field_simp
  have hlow := hbound (toPlane (pt 0 0)) (toPlane (pt 0 L))
  rw [axis_dist L hL.le] at hlow
  have hu := detour_bound c L hc hL.le
  have hmul := mul_le_mul_of_nonneg_right hcoef hL.le
  linarith
