import OMAStatements.S_mo_508775
import Mathlib

open Matrix

namespace OMA.P_mo_508775

open OMA.S_mo_508775

private noncomputable def eta (d : ℕ) :
    (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ minkowski
    (fun u v w => by
      simp only [minkowski, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring)
    (fun c u v => by
      simp only [minkowski, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]
      ring)
    (fun u v w => by
      simp only [minkowski, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun c u v => by
      have h : ∀ i : Fin d, u i.succ * (c * v i.succ) = c * (u i.succ * v i.succ) :=
        fun i => by ring
      simp only [minkowski, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, h]
      ring)

private theorem minkowski_smul {d : ℕ} (c : ℝ) (v : Fin (d + 1) → ℝ) :
    minkowski (c • v) (c • v) = c ^ 2 * minkowski v v := by
  change eta d (c • v) (c • v) = c ^ 2 * eta d v v
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pow_two, mul_assoc]

private theorem gram_value {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ)
    (c : Fin m → ℝ) :
    star c ⬝ᵥ (edgeGram x *ᵥ c) =
      minkowski (∑ i, c i • (x i.succ - x 0)) (∑ i, c i • (x i.succ - x 0)) := by
  let e : Fin m → Fin (d + 1) → ℝ := fun i => x i.succ - x 0
  change star c ⬝ᵥ (edgeGram x *ᵥ c) = eta d (∑ i, c i • e i) (∑ i, c i • e i)
  simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, edgeGram, of_apply]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun z : ℝ => c i * z) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  change minkowski (e i) (e j) * c j = c j * minkowski (e j) (e i)
  simp [minkowski, mul_comm]

private theorem edgePoint_mem {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1) :
    x 0 + ∑ i, w i • (x i.succ - x 0) ∈ convexHull ℝ (Set.range x) := by
  let b : Fin (m + 1) → ℝ := Fin.cons (1 - ∑ i, w i) w
  have hb : ∀ i, 0 ≤ b i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [b] using sub_nonneg.mpr hs
    · simpa [b] using hw j
  have hsum : ∑ i, b i = 1 := by
    rw [Fin.sum_univ_succ]
    simp [b]
  have hcomb : ∑ i, b i • x i = x 0 + ∑ i, w i • (x i.succ - x 0) := by
    rw [Fin.sum_univ_succ]
    simp only [b, Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, sub_smul, one_smul]
    abel
  exact mem_convexHull_of_exists_fintype b x hb hsum (fun i => Set.mem_range_self i) hcomb

private theorem sum_diff_nonneg {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ)
    (h : ∀ u ∈ convexHull ℝ (Set.range x), ∀ v ∈ convexHull ℝ (Set.range x),
      0 ≤ minkowski (u - v) (u - v))
    (c : Fin m → ℝ) :
    0 ≤ minkowski (∑ i, c i • (x i.succ - x 0)) (∑ i, c i • (x i.succ - x 0)) := by
  let C : ℝ := (∑ i, |c i|) + 1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  let w (r : ℝ) : ℝ := max r 0 / C
  have hw (r : ℝ) : 0 ≤ w r := div_nonneg (le_max_right ..) hC.le
  have hweights (r : Fin m → ℝ) (hr : ∀ i, |r i| ≤ |c i|) : ∑ i, w (r i) ≤ 1 := by
    simp only [w, ← Finset.sum_div, div_le_iff₀ hC, one_mul]
    have hle : ∑ i, max (r i) 0 ≤ ∑ i, |c i| :=
      Finset.sum_le_sum fun i _ => max_le (le_abs_self _ |>.trans (hr i)) (abs_nonneg _)
    exact hle.trans (le_add_of_nonneg_right zero_le_one)
  let e : Fin m → Fin (d + 1) → ℝ := fun i => x i.succ - x 0
  let a := x 0 + ∑ i, w (c i) • e i
  let b := x 0 + ∑ i, w (-c i) • e i
  have ha : a ∈ convexHull ℝ (Set.range x) :=
    edgePoint_mem x (fun i => w (c i)) (fun i => hw _) (hweights c (fun _ => le_rfl))
  have hb : b ∈ convexHull ℝ (Set.range x) :=
    edgePoint_mem x (fun i => w (-c i)) (fun i => hw _)
      (hweights (fun i => -c i) (fun i => by simp))
  have hab : a - b = C⁻¹ • ∑ i, c i • e i := by
    simp only [a, b, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_smul, smul_smul]
    congr 1
    have hmax : max (c i) 0 - max (-c i) 0 = c i := by
      rcases le_total 0 (c i) with h | h
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    change max (c i) 0 / C - max (-c i) 0 / C = C⁻¹ * c i
    rw [← sub_div, hmax, div_eq_mul_inv]
    exact mul_comm _ _
  have hq := h a ha b hb
  rw [hab, minkowski_smul] at hq
  exact nonneg_of_mul_nonneg_right hq (by positivity)

private theorem diff_mem_span {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ)
    {u v : Fin (d + 1) → ℝ}
    (hu : u ∈ convexHull ℝ (Set.range x)) (hv : v ∈ convexHull ℝ (Set.range x)) :
    u - v ∈ Submodule.span ℝ (Set.range fun i : Fin m => x i.succ - x 0) := by
  have h := AffineSubspace.vsub_mem_direction
    (convexHull_subset_affineSpan (Set.range x) hu) (convexHull_subset_affineSpan (Set.range x) hv)
  rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ x 0] at h
  change u - v ∈ Submodule.span ℝ (Set.range fun i : Fin (m + 1) => x i - x 0) at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · exact Submodule.subset_span (Set.mem_range_self j)

theorem gram_spec (d m : ℕ) (x : Fin (m + 1) → Fin (d + 1) → ℝ) :
    (∀ u ∈ convexHull ℝ (Set.range x), ∀ v ∈ convexHull ℝ (Set.range x),
      0 ≤ minkowski (u - v) (u - v)) ↔ (edgeGram x).PosSemidef := by
  constructor
  · intro h
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · apply IsHermitian.ext
      intro i j
      simp [edgeGram, minkowski, mul_comm]
    · intro c
      rw [gram_value]
      exact sum_diff_nonneg x h c
  · intro hg u hu v hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (diff_mem_span x hu hv)
    rw [← hc, ← gram_value]
    exact hg.dotProduct_mulVec_nonneg c

end OMA.P_mo_508775

theorem OMA.solution : type_of% @OMA.S_mo_508775.main := by
  exact OMA.P_mo_508775.gram_spec
