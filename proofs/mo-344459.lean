import OMAStatements.S_mo_344459
import Mathlib

open Set Function OMA.S_mo_344459

namespace OMA.P_mo_344459

variable {X : Type*}

private theorem mem_advance {S : Set (X → X)} {K : Set X} {f : X → X}
    (hf : f ∈ S) {x : X} (hx : x ∈ K) : f x ∈ advance S K := by
  exact mem_iUnion.mpr ⟨f, mem_iUnion.mpr ⟨hf, mem_image_of_mem f hx⟩⟩

variable [MetricSpace X]

private theorem mapsTo_attractor {S : Set (X → X)} {K : Set X} (hK : IsAttractor S K)
    {f : X → X} (hf : f ∈ S) : MapsTo f K K := by
  intro x hx
  rw [← hK.2.2]
  exact mem_advance hf hx

-- The maximum distance to a closed forward-invariant set cannot be positive.
private theorem subset_closed_invariant {S : Set (X → X)} {K L : Set X}
    (hK : IsAttractor S K)
    (hlip : ∀ f ∈ S, ∃ k : NNReal, ContractingWith k f)
    (hL : IsClosed L) (hne : L.Nonempty)
    (hforward : ∀ f ∈ S, MapsTo f L L) : K ⊆ L := by
  obtain ⟨x, hx, hmax⟩ := hK.2.1.exists_isMaxOn hK.1
    (Metric.lipschitz_infDist_pt (s := L)).continuous.continuousOn
  set r := Metric.infDist x L with hr
  have hr0 : r = 0 := by
    by_contra hr0
    have hrpos : 0 < r := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hr0)
    have hx' : x ∈ advance S K := by rwa [hK.2.2]
    simp only [advance, mem_iUnion, mem_image] at hx'
    obtain ⟨f, hf, y, hy, hfy⟩ := hx'
    obtain ⟨k, hk⟩ := hlip f hf
    have hklt : (k : ℝ) < 1 := by exact_mod_cast hk.1
    let ε := r - (k : ℝ) * r
    have hε : 0 < ε := sub_pos.mpr (mul_lt_of_lt_one_left hrpos hklt)
    have hymax : Metric.infDist y L ≤ r := isMaxOn_iff.mp hmax y hy
    obtain ⟨z, hz, hdist⟩ := (Metric.infDist_lt_iff hne).mp
      (show Metric.infDist y L < r + ε by linarith only [hymax, hε])
    have hcontr : r < r := calc
      r ≤ dist (f y) (f z) := by
        rw [hr, ← hfy]
        exact Metric.infDist_le_dist_of_mem (hforward f hf hz)
      _ ≤ (k : ℝ) * dist y z := hk.2.dist_le_mul y z
      _ ≤ (k : ℝ) * (r + ε) := mul_le_mul_of_nonneg_left hdist.le k.coe_nonneg
      _ = (k : ℝ) * r + (k : ℝ) * ε := mul_add _ _ _
      _ < (k : ℝ) * r + ε := add_lt_add_right (mul_lt_of_lt_one_left hε hklt) _
      _ = r := by dsimp [ε]; ring
    exact (lt_irrefl r) hcontr
  intro y hy
  apply (hL.mem_iff_infDist_zero hne).mpr
  exact le_antisymm ((isMaxOn_iff.mp hmax y hy).trans_eq hr0) Metric.infDist_nonneg

private theorem subset_attractor {S T : Set (X → X)} {K L : Set X}
    (hST : S ⊆ T) (hK : IsAttractor S K) (hL : IsAttractor T L)
    (hlip : ∀ f ∈ T, ∃ k : NNReal, ContractingWith k f) : K ⊆ L :=
  subset_closed_invariant hK (fun f hf => hlip f (hST hf)) hL.2.1.isClosed hL.1
    (fun _ hf => mapsTo_attractor hL (hST hf))

private theorem closure_of_iterates {S : Set (X → X)} {K L : Set X}
    (hK : IsAttractor S K)
    (hlip : ∀ f ∈ S, ∃ k : NNReal, ContractingWith k f)
    (hL : L.Nonempty) (hsub : L ⊆ K) :
    K = closure (⋃ n : ℕ, (advance S)^[n] L) := by
  let orbit := ⋃ n : ℕ, (advance S)^[n] L
  have start_subset : L ⊆ orbit := fun _ hx => mem_iUnion.mpr ⟨0, hx⟩
  have forward (f : X → X) (hf : f ∈ S) : MapsTo f orbit orbit := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact mem_advance hf hn
  have hinvariant (f : X → X) (hf : f ∈ S) : MapsTo f (closure orbit) (closure orbit) := by
    obtain ⟨k, hk⟩ := hlip f hf
    exact (forward f hf).closure hk.2.continuous
  have hInto (n : ℕ) : (advance S)^[n] L ⊆ K := by
    induction n with
    | zero => exact hsub
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro x hx
      simp only [advance, mem_iUnion, mem_image] at hx
      obtain ⟨f, hf, y, hy, rfl⟩ := hx
      exact mapsTo_attractor hK hf (ih hy)
  apply subset_antisymm
  · exact subset_closed_invariant hK hlip isClosed_closure
      (hL.mono (start_subset.trans subset_closure)) hinvariant
  · exact closure_minimal (iUnion_subset hInto) hK.2.1.isClosed

end OMA.P_mo_344459

open OMA.P_mo_344459

theorem OMA.solution : type_of% @OMA.S_mo_344459.main := by
  intro X _ _ S T A B C _ _ hexists hA hB hC
  have hS : S ⊆ S ∪ T := subset_union_left
  have hT : T ⊆ S ∪ T := subset_union_right
  have hAC := subset_attractor hS hA hC hexists
  have hBC := subset_attractor hT hB hC hexists
  refine ⟨closure_of_iterates hC hexists (hA.1.mono subset_union_left) (union_subset hAC hBC),
    ?_, ?_, ?_⟩
  · intro D hD
    exact subset_inter
      (subset_attractor inter_subset_left hD hA (fun f hf => hexists f (hS hf)))
      (subset_attractor inter_subset_right hD hB (fun f hf => hexists f (hT hf)))
  · intro D hD
    exact subset_attractor sdiff_subset hD hA (fun f hf => hexists f (hS hf))
  · intro D hD
    exact subset_attractor sdiff_subset hD hB (fun f hf => hexists f (hT hf))
