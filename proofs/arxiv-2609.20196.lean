import OMAStatements.S_arxiv_2609_20196
import Mathlib

open scoped Topology

namespace OMA.P_arxiv_2609_20196

open OMA.S_arxiv_2609_20196

private theorem norm_sum_coord (s : Finset ℕ) : ‖∑ i ∈ s, coord i‖ ≤ 1 := by
  change ‖(∑ i ∈ s, coord i).val‖ ≤ 1
  apply BoundedContinuousFunction.norm_le_of_nonempty.2
  intro j
  let evalAt : c00 →ₗ[ℂ] ℂ :=
    (BoundedContinuousFunction.evalCLM ℂ j).toLinearMap.comp c00.subtype
  change ‖evalAt (∑ i ∈ s, coord i)‖ ≤ 1
  rw [map_sum]
  simp only [show ∀ i, evalAt (coord i) = if j = i then (1 : ℂ) else 0 from fun _ => rfl,
    Finset.sum_ite_eq]
  by_cases hj : j ∈ s <;> simp [hj]

private theorem perturb_coord_apply (x : ℕ → ℂ) (z : ℂ) (i j : ℕ) :
    perturb x (z • coord i) j = x j + z * (if j = i then 1 else 0) := rfl

set_option maxHeartbeats 600000 in
private theorem equal_coordinate_derivatives
    {X : Set (ℕ → ℂ)} {f : (ℕ → ℂ) → ℂ} {D : (ℕ → ℂ) → c00 →L[ℂ] ℂ}
    (hOpen : LocallyBoxOpen X) (hSymm : PermutationInvariant X f)
    (hDiff : AdmissiblyHolomorphic X f D)
    {x : ℕ → ℂ} (hx : x ∈ X) {i j : ℕ} (hij : x i = x j) :
    D x (coord i) = D x (coord j) := by
  have hDeriv (k : ℕ) :
      HasDerivAt (fun z : ℂ => f (perturb x (z • coord k))) (D x (coord k)) 0 := by
    have hLine : HasDerivAt (fun z : ℂ => z • coord k) (coord k) 0 := by
      simpa only [id, one_smul] using (hasDerivAt_id (0 : ℂ)).smul_const (coord k)
    exact (hDiff x hx).2.comp_hasDerivAt_of_eq 0 hLine (zero_smul _ _).symm
  have hFinite : Set.Finite {k | Equiv.swap i j k ≠ k} := by
    refine ((Set.finite_singleton i).union (Set.finite_singleton j)).subset ?_
    intro k hk
    simpa only [Set.mem_union, Set.mem_singleton_iff] using
      (Equiv.swap_apply_ne_self_iff.mp hk).2
  have hFixed (k : ℕ) : x (Equiv.swap i j k) = x k := by
    rw [Equiv.swap_apply_def]
    split_ifs with hki hkj
    · simpa only [hki] using hij.symm
    · simpa only [hkj] using hij
    · rfl
  obtain ⟨r, hr, hBall⟩ := hOpen x hx
  have hEq : (fun z : ℂ => f (perturb x (z • coord j))) =ᶠ[𝓝 0]
      (fun z : ℂ => f (perturb x (z • coord i))) := by
    refine Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, fun z hz => ?_⟩
    have hUnit := norm_sum_coord ({i} : Finset ℕ)
    rw [Finset.sum_singleton] at hUnit
    have hz' : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hIn : perturb x (z • coord i) ∈ X := hBall _ (calc
      ‖z • coord i‖ = ‖z‖ * ‖coord i‖ := norm_smul _ _
      _ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg _) hUnit
      _ < r := hz')
    have hSwap : perturb x (z • coord i) ∘ Equiv.swap i j = perturb x (z • coord j) := by
      funext k
      simp only [Function.comp_apply, perturb_coord_apply, hFixed, Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_left]
    change f (perturb x (z • coord j)) = f (perturb x (z • coord i))
    rw [← hSwap]
    exact (hSymm _ hIn (Equiv.swap i j) hFinite).2
  exact ((hDeriv i).congr_of_eventuallyEq hEq).unique (hDeriv j)

end OMA.P_arxiv_2609_20196

open OMA.S_arxiv_2609_20196 OMA.P_arxiv_2609_20196

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20196.main := by
  intro X f D hOpen hSymm hDiff x hx c hTail i hi
  obtain ⟨N, hN⟩ := hTail
  by_contra hNonzero
  have hPos : 0 < ‖D x (coord i)‖ := norm_pos_iff.mpr hNonzero
  obtain ⟨n, hn⟩ := exists_nat_gt (‖D x‖ / ‖D x (coord i)‖)
  let indices := (Finset.range n).map ⟨(N + ·), fun _ _ h => Nat.add_left_cancel h⟩
  have hSame (j : ℕ) (hj : j ∈ indices) : D x (coord j) = D x (coord i) := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
    exact equal_coordinate_derivatives hOpen hSymm hDiff hx ((hN _ (Nat.le_add_right _ _)).trans hi.symm)
  have hSum : D x (∑ j ∈ indices, coord j) = (n : ℂ) * D x (coord i) := by
    rw [map_sum, Finset.sum_congr rfl hSame]
    simp [indices, nsmul_eq_mul]
  have hBound : ‖D x (∑ j ∈ indices, coord j)‖ ≤ ‖D x‖ := by
    simpa only [mul_one] using (D x).le_opNorm_of_le (norm_sum_coord indices)
  rw [hSum, norm_mul, Complex.norm_natCast] at hBound
  exact (not_lt_of_ge hBound) ((div_lt_iff₀ hPos).mp hn)
