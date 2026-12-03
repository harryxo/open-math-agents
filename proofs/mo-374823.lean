import OMAStatements.S_mo_374823
import Mathlib

open Bundle Filter
open scoped ContDiff Manifold Topology

namespace OMA.P_mo_374823

open OMA.S_mo_374823

variable {B H E F : Type*}
  [TopologicalSpace H] [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (I : ModelWithCorners ℝ E H)
  {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

private theorem differentiable_scale (p : ℝ × TotalSpace F V) :
    MDifferentiableAt (𝓘(ℝ).prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F))
      (fun q : ℝ × TotalSpace F V ↦ scale q.1 q.2) p := by
  let e := trivializationAt F V p.2.proj
  have hsnd : MDifferentiableAt (𝓘(ℝ).prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F))
      (fun q : ℝ × TotalSpace F V ↦ q.2) p := mdifferentiableAt_snd
  have hfst : MDifferentiableAt (𝓘(ℝ).prod (I.prod 𝓘(ℝ, F))) 𝓘(ℝ)
      (fun q : ℝ × TotalSpace F V ↦ q.1) p := mdifferentiableAt_fst
  have hcoordinates := ((mdifferentiableAt_totalSpace I _).1 hsnd)
  rw [mdifferentiableAt_totalSpace I]
  refine ⟨hcoordinates.1, ?_⟩
  refine (hfst.smul hcoordinates.2).congr_of_eventuallyEq ?_
  have hbase : ∀ᶠ q : ℝ × TotalSpace F V in 𝓝 p, q.2.proj ∈ e.baseSet :=
    ((FiberBundle.continuous_proj F V).comp continuous_snd).continuousAt
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V p.2.proj))
  filter_upwards [hbase] with q hq
  exact (e.linear ℝ hq).2 q.1 q.2.snd

end OMA.P_mo_374823

open OMA.S_mo_374823 OMA.P_mo_374823

theorem OMA.solution : type_of% @OMA.S_mo_374823.main := by
  intro B H E F _ _ _ _ _ _ _ I V _ _ _ _ _ _ _ _ f s y hf hs v
  let J := I.prod 𝓘(ℝ, F)
  let sectionMap : B → TotalSpace F V := fun x ↦ TotalSpace.mk' F x (s x)
  let scalePair : ℝ × TotalSpace F V → TotalSpace F V := fun q ↦ scale q.1 q.2
  have hf' := hf.mdifferentiableAt (by simp)
  have hs' : MDifferentiableAt I J sectionMap y := hs.mdifferentiableAt (by simp)
  have hscale : MDifferentiableAt (𝓘(ℝ).prod J) J scalePair (f y, sectionMap y) :=
    differentiable_scale I (f y, sectionMap y)
  change mfderiv I J (scalePair ∘ fun x ↦ (f x, sectionMap x)) y v = _
  rw [mfderiv_comp_apply y hscale (hf'.prodMk hs') v, mfderiv_prodMk hf' hs',
    mfderiv_prod_eq_add_apply hscale]
  let d := mfderiv 𝓘(ℝ) J (fun a ↦ scale a (sectionMap y)) (f y)
  let scalarTangent := NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)
  let c : ℝ := scalarTangent (mfderiv I 𝓘(ℝ) f y v)
  let t := mfderiv J J (scale (f y)) (sectionMap y) (mfderiv I J sectionMap y v)
  change d (mfderiv I 𝓘(ℝ) f y v) + t = c • d (scalarTangent.symm 1) + t
  have hc : c • scalarTangent.symm 1 = mfderiv I 𝓘(ℝ) f y v := by
    apply scalarTangent.injective
    simp [c]
  rw [← map_smul, hc]
