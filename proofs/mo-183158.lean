import OMAStatements.S_mo_183158
import Mathlib

open OMA.S_mo_183158

namespace OMA.P_mo_183158

private def integers : Set ℝ := Set.range ((↑) : ℤ → ℝ)

private def allowed : Set Point :=
  {p | p.1 ≠ p.2.1 ∨ p.1 ∉ integers}

private def height (p : Point) : ℝ :=
  p.2.2 - p.1 * p.2.1

private def surface : Set Point :=
  {p | height p = 0 ∧ p ∈ allowed}

private theorem on_graph {p : Point} (hp : p ∈ surface) : p.2.2 = p.1 * p.2.1 :=
  sub_eq_zero.mp hp.1

private theorem allowed_open : IsOpen allowed := by
  have hdiag : IsClosed {p : Point | p.1 = p.2.1} :=
    isClosed_eq continuous_fst (continuous_fst.comp continuous_snd)
  have hint : IsClosed {p : Point | p.1 ∈ integers} :=
    Real.isClosed_range_intCast.preimage continuous_fst
  exact hdiag.isOpen_compl.union hint.isOpen_compl

private theorem height_deriv_ne (p : Point) : fderiv ℝ height p ≠ 0 := by
  let x : Point →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let yz : Point →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let y : Point →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp yz
  let z : Point →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp yz
  have hx : HasFDerivAt x x p := x.hasFDerivAt
  have hy : HasFDerivAt y y p := y.hasFDerivAt
  have hz : HasFDerivAt z z p := z.hasFDerivAt
  have h := (hz.sub (hx.mul hy)).fderiv
  change fderiv ℝ height p = _ at h
  rw [h]
  intro hzero
  have hvertical := DFunLike.congr_fun hzero ((0, 0, 1) : Point)
  simp [x, y, z, yz] at hvertical

private theorem smooth_surface : SmoothSurface surface := by
  intro p hp
  have hheight : ContDiff ℝ ⊤ height := by
    unfold height
    fun_prop
  refine ⟨allowed, height, allowed_open, hp.2, hheight.contDiffOn, ?_, ?_⟩
  · intro q _
    exact height_deriv_ne q
  · ext q
    change (height q = 0 ∧ q ∈ allowed) ∧ q ∈ allowed ↔ q ∈ allowed ∧ height q = 0
    tauto

private theorem line_with_fixed_first {p : Point} (hp : p ∈ surface)
    (hx : p.1 ∉ integers) : HasLine surface p := by
  refine ⟨(0, 1, p.1), ?_, ?_⟩
  · intro h
    have hcoord := congrArg (fun q : Point => q.2.1) h
    norm_num at hcoord
  · intro t
    constructor
    · change p.2.2 + t * p.1 - (p.1 + t * 0) * (p.2.1 + t * 1) = 0
      rw [on_graph hp]
      ring
    · exact Or.inr (by simpa using hx)

private theorem line_with_fixed_second {p : Point} (hp : p ∈ surface)
    (hy : p.2.1 ∉ integers) : HasLine surface p := by
  refine ⟨(1, 0, p.2.1), ?_, ?_⟩
  · intro h
    have hcoord := congrArg (fun q : Point => q.1) h
    norm_num at hcoord
  · intro t
    constructor
    · change p.2.2 + t * p.2.1 - (p.1 + t * 1) * (p.2.1 + t * 0) = 0
      rw [on_graph hp]
      ring
    · change p.1 + t * 1 ≠ p.2.1 + t * 0 ∨ p.1 + t * 1 ∉ integers
      by_cases h : p.1 + t * 1 = p.2.1 + t * 0
      · right
        rw [h, mul_zero, add_zero]
        exact hy
      · exact Or.inl h

private theorem no_line_at_integers {p : Point} (hp : p ∈ surface)
    (hx : p.1 ∈ integers) (hy : p.2.1 ∈ integers) : ¬ HasLine surface p := by
  rintro ⟨v, hv, hline⟩
  have hparam (t : ℝ) :
      p.2.2 + t * v.2.2 = (p.1 + t * v.1) * (p.2.1 + t * v.2.1) :=
    on_graph (hline t)
  -- The quadratic coefficient of the graph equation along a line vanishes.
  have haxis : v.1 = 0 ∨ v.2.1 = 0 := by
    apply mul_eq_zero.mp
    nlinarith only [hparam 1, hparam (-1), on_graph hp]
  have hnonvertical (hxv : v.1 = 0) (hyv : v.2.1 = 0) : False := by
    have hzv : v.2.2 = 0 := by
      simpa [hxv, hyv, on_graph hp] using hparam 1
    exact hv (Prod.ext hxv (Prod.ext hyv hzv))
  rcases haxis with hxv | hyv
  · have hyv : v.2.1 ≠ 0 := hnonvertical hxv
    let t := (p.1 - p.2.1) / v.2.1
    have ht : p.2.1 + t * v.2.1 = p.1 := by
      rw [show t * v.2.1 = p.1 - p.2.1 from div_mul_cancel₀ _ hyv]
      ring
    have ha := (hline t).2
    change p.1 + t * v.1 ≠ p.2.1 + t * v.2.1 ∨ p.1 + t * v.1 ∉ integers at ha
    simp [hxv, ht, hx] at ha
  · have hxv : v.1 ≠ 0 := fun h => hnonvertical h hyv
    let t := (p.2.1 - p.1) / v.1
    have ht : p.1 + t * v.1 = p.2.1 := by
      rw [show t * v.1 = p.2.1 - p.1 from div_mul_cancel₀ _ hxv]
      ring
    have ha := (hline t).2
    change p.1 + t * v.1 ≠ p.2.1 + t * v.2.1 ∨ p.1 + t * v.1 ∉ integers at ha
    simp [hyv, ht, hy] at ha

private theorem exceptional_countable : (Exceptional surface).Countable := by
  let grid : ℤ × ℤ → Point := fun (a, b) => ((a : ℝ), (b : ℝ), (a : ℝ) * (b : ℝ))
  refine (Set.countable_range grid).mono ?_
  intro p hp
  have hx : p.1 ∈ integers := by
    by_contra h
    exact hp.2 (line_with_fixed_first hp.1 h)
  have hy : p.2.1 ∈ integers := by
    by_contra h
    exact hp.2 (line_with_fixed_second hp.1 h)
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨(a, b), Prod.ext ha (Prod.ext hb ?_)⟩
  change (a : ℝ) * (b : ℝ) = p.2.2
  rw [ha, hb, on_graph hp.1]

private theorem exceptional_infinite : (Exceptional surface).Infinite := by
  let ray : ℕ → Point := fun n => (0, (n : ℝ) + 1, 0)
  have hray : Function.Injective ray := by
    intro n m h
    have hcoord := congrArg (fun q : Point => q.2.1) h
    simpa [ray] using hcoord
  refine (Set.infinite_range_of_injective hray).mono ?_
  rintro _ ⟨n, rfl⟩
  have hp : ray n ∈ surface := by
    refine ⟨by simp [height, ray], Or.inl ?_⟩
    exact (show (0 : ℝ) < (n : ℝ) + 1 by positivity).ne
  refine ⟨hp, no_line_at_integers hp ?_ ?_⟩
  · exact ⟨0, by simp [ray]⟩
  · exact ⟨(n : ℤ) + 1, by simp [ray]⟩

end OMA.P_mo_183158

open OMA.P_mo_183158 in
theorem OMA.solution : type_of% @OMA.S_mo_183158.main := by
  exact ⟨surface, smooth_surface, exceptional_countable, exceptional_infinite⟩
