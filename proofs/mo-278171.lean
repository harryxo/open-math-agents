import OMAStatements.S_mo_278171
import Mathlib

open Set

namespace OMA.P_mo_278171

open OMA.S_mo_278171

private theorem convexWeights_iff {n : ℕ} (p : Fin n → ℝ × ℝ)
    (s : Set (Fin n)) (q : ℝ × ℝ) :
    q ∈ convexHull ℝ (p '' s) ↔ HasConvexWeights p s q := by
  classical
  constructor
  · intro hq
    refine mem_convexHull_iff.1 hq {z | HasConvexWeights p s z} ?_ ?_
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, ?_, ?_, ?_, ?_⟩
      · intro j
        by_cases h : j = i <;> simp [h]
      · intro j hj
        have hji : j ≠ i := fun h => hj (by simpa only [h] using hi)
        simp [hji]
      · simp
      · simp [ite_smul]
    · rintro x ⟨wx, hx₀, hxs, hx₁, rfl⟩ y ⟨wy, hy₀, hys, hy₁, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * wx i + b * wy i, ?_, ?_, ?_, ?_⟩
      · exact fun i => add_nonneg (mul_nonneg ha (hx₀ i)) (mul_nonneg hb (hy₀ i))
      · intro i hi
        simp [hxs i hi, hys i hi]
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hx₁, hy₁, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  · rintro ⟨w, hw₀, hws, hw₁, rfl⟩
    let t := Finset.univ.filter (· ∈ s)
    have ht : t ⊆ Finset.univ := Finset.subset_univ t
    have hzero (i : Fin n) (hi : i ∉ t) : w i = 0 :=
      hws i (fun his => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, his⟩))
    have hsum : ∑ i ∈ t, w i = 1 :=
      (Finset.sum_subset ht (fun i _ hi => hzero i hi)).trans hw₁
    have hsum_vec : ∑ i ∈ t, w i • p i = ∑ i, w i • p i :=
      Finset.sum_subset ht (fun i _ hi => by rw [hzero i hi, zero_smul])
    rw [← hsum_vec]
    refine (convex_convexHull ℝ (p '' s)).sum_mem (fun i _ => hw₀ i) hsum ?_
    exact fun i hi => subset_convexHull ℝ _ ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩

private theorem interior_iff_square {s : Set (ℝ × ℝ)} (hs : Convex ℝ s) :
    (0 : ℝ × ℝ) ∈ interior s ↔
      ∃ ε : ℝ, 0 < ε ∧ ({-ε, ε} : Set ℝ) ×ˢ ({-ε, ε} : Set ℝ) ⊆ s := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨δ, hδ, hball⟩
    have hhalf : 0 < δ / 2 := half_pos hδ
    have habs {u : ℝ} (hu : u ∈ ({-(δ / 2), δ / 2} : Set ℝ)) : |u| = δ / 2 := by
      rcases mem_insert_iff.1 hu with rfl | hu
      · rw [abs_neg, abs_of_pos hhalf]
      · rw [mem_singleton_iff.1 hu, abs_of_pos hhalf]
    refine ⟨δ / 2, hhalf, ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    apply hball
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, habs hu, habs hv] using half_lt_self hδ
  · rintro ⟨ε, hε, hsquare⟩
    have hε' : -ε ≤ ε := by linarith
    have hrect : Icc (-ε) ε ×ˢ Icc (-ε) ε ⊆ s := by
      have h := convexHull_min hsquare hs
      rwa [convexHull_prod, convexHull_pair, segment_eq_Icc hε'] at h
    refine ⟨ε, hε, ?_⟩
    change Metric.ball ((0 : ℝ), (0 : ℝ)) ε ⊆ s
    rw [← ball_prod_same, Real.ball_eq_Ioo, zero_sub, zero_add]
    exact (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hrect

end OMA.P_mo_278171

open OMA.S_mo_278171 OMA.P_mo_278171

theorem OMA.solution : type_of% @OMA.S_mo_278171.main := by
  intro n r θ
  let p := fun i : Fin n => polarPoint (r i) (θ i)
  have hvertices : ConvexIndependent ℝ p ↔ ∀ i, ¬ HasConvexWeights p (univ \ {i}) (p i) := by
    constructor
    · intro h i
      rw [← convexWeights_iff]
      exact convexIndependent_iff_notMem_convexHull_sdiff.1 h i univ
    · intro h
      refine convexIndependent_iff_notMem_convexHull_sdiff.2 fun i s hs => h i ?_
      have hsub : s \ {i} ⊆ (univ : Set (Fin n)) \ {i} :=
        fun _ hi => ⟨mem_univ _, hi.2⟩
      exact (convexWeights_iff p _ _).1 (convexHull_mono (image_mono hsub) hs)
  have hcombo (q : ℝ × ℝ) : q ∈ convexHull ℝ (range p) ↔ HasConvexWeights p univ q := by
    rw [← image_univ]
    exact convexWeights_iff p univ q
  have hcenter : (0 : ℝ × ℝ) ∈ interior (convexHull ℝ (range p)) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ ({-ε, ε} : Set ℝ), ∀ v ∈ ({-ε, ε} : Set ℝ),
        HasConvexWeights p univ (u, v) := by
    rw [interior_iff_square (convex_convexHull ℝ _)]
    simp only [prod_subset_iff, hcombo]
  exact and_congr hvertices hcenter
