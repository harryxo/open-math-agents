import OMAStatements.S_mo_123556
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder
open OMA.S_mo_123556

namespace OMA.P_mo_123556

variable {d N : ℕ}

private theorem barycenter_apply (X : Sample d N) (w : Fin N → ℝ) :
    barycenter X w = ∑ i : Fin N, w i • X i.succ := by
  simp [barycenter, LinearMap.sum_apply]

private theorem sample_mem_hull (X : Sample d N) (i : Fin N) : X i.succ ∈ hull X := by
  refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
  rw [barycenter_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem hullDist_continuous (i : Fin N) (shift : Vec d) :
    Continuous (fun X : Sample d N => hullDist X shift) := by
  let f (X : Sample d N) (w : Fin N → ℝ) := dist (X 0 + shift) (barycenter X w)
  have hf : Continuous (fun p : Sample d N × (Fin N → ℝ) => f p.1 p.2) := by
    simp only [f, barycenter_apply]
    fun_prop
  have heq (X : Sample d N) : hullDist X shift = sInf (f X '' stdSimplex ℝ (Fin N)) := by
    have hne : (hull X).Nonempty := ⟨X i.succ, sample_mem_hull X i⟩
    have h := Metric.isGLB_infDist (x := X 0 + shift) hne
    change Metric.infDist (X 0 + shift) (hull X) = _
    rw [show f X '' stdSimplex ℝ (Fin N) = (dist (X 0 + shift) ·) '' hull X by
      rw [hull, Set.image_image]]
    exact (h.csInf_eq (hne.image _)).symm
  simp_rw [heq]
  exact (isCompact_stdSimplex ℝ (Fin N)).continuous_sInf (f := f) hf

private theorem hullDist_integrable (i : Fin N) (shift : Vec d)
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun X => hullDist X shift) (joint N cov) := by
  have : IsProbabilityMeasure (joint N cov) := by
    unfold joint
    infer_instance
  have heval (j : Fin (N + 1)) : Integrable (fun X : Sample d N => X j) (joint N cov) :=
    (measurePreserving_eval (μ := fun _ : Fin (N + 1) => multivariateGaussian 0 cov) j)
      |>.integrable_comp_of_integrable (IsGaussian.integrable_id
        (μ := multivariateGaussian 0 cov))
  have hbound : Integrable (fun X : Sample d N => dist (X 0 + shift) (X i.succ)) (joint N cov) := by
    simpa only [dist_eq_norm, Pi.add_apply, Pi.sub_apply] using
      (((heval 0).add (integrable_const shift)).sub (heval i.succ)).norm
  refine hbound.mono' (hullDist_continuous i shift).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun X => by
    rw [hullDist, Real.norm_of_nonneg Metric.infDist_nonneg]
    exact Metric.infDist_le_dist_of_mem (sample_mem_hull X i)

private theorem midpoint_bound (i : Fin N) (X : Sample d N) (shift : Vec d) :
    hullDist X 0 + hullDist X 0 ≤ hullDist X shift + hullDist X (-shift) := by
  have hne : (hull X).Nonempty := ⟨X i.succ, sample_mem_hull X i⟩
  have hcompact : IsCompact (hull X) :=
    (isCompact_stdSimplex ℝ (Fin N)).image (LinearMap.continuous_on_pi (barycenter X))
  obtain ⟨a, ha, hda⟩ := hcompact.exists_infDist_eq_dist hne (X 0 + shift)
  obtain ⟨b, hb, hdb⟩ := hcompact.exists_infDist_eq_dist hne (X 0 + -shift)
  have hconv : Convex ℝ (hull X) :=
    (convex_stdSimplex ℝ (Fin N)).linear_image (barycenter X)
  have hab : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ hull X :=
    hconv ha hb (by norm_num) (by norm_num) (by norm_num)
  have hdecomp : X 0 - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) =
      (1 / 2 : ℝ) • ((X 0 + shift) - a) + (1 / 2 : ℝ) • ((X 0 + -shift) - b) := by
    module
  have hmid : hullDist X 0 ≤ (1 / 2 : ℝ) * hullDist X shift +
      (1 / 2 : ℝ) * hullDist X (-shift) := calc
    hullDist X 0 ≤ dist (X 0) ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
      simpa [hullDist] using Metric.infDist_le_dist_of_mem (x := X 0) hab
    _ = ‖(1 / 2 : ℝ) • ((X 0 + shift) - a) + (1 / 2 : ℝ) • ((X 0 + -shift) - b)‖ := by
      rw [dist_eq_norm, hdecomp]
    _ ≤ ‖(1 / 2 : ℝ) • ((X 0 + shift) - a)‖ +
        ‖(1 / 2 : ℝ) • ((X 0 + -shift) - b)‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_smul, norm_smul, ← dist_eq_norm, ← dist_eq_norm, ← hda, ← hdb]
      simp [hullDist]
  linarith

private theorem hullDist_neg (X : Sample d N) (shift : Vec d) :
    hullDist (-X) shift = hullDist X (-shift) := by
  have hhull : hull (-X) = (fun x : Vec d => -x) '' hull X := by
    unfold hull
    rw [Set.image_image]
    congr 1
    funext w
    simp [barycenter_apply, Finset.sum_neg_distrib]
  unfold hullDist
  rw [hhull, show (-X) 0 + shift = -(X 0 + -shift) by simp [add_comm]]
  exact Metric.infDist_image (LinearIsometryEquiv.neg ℝ : Vec d ≃ₗᵢ[ℝ] Vec d).isometry

private theorem gaussian_neg (cov : Matrix (Fin d) (Fin d) ℝ) :
    MeasurePreserving (fun x : Vec d => -x) (multivariateGaussian 0 cov)
      (multivariateGaussian 0 cov) := by
  refine ⟨by fun_prop, ?_⟩
  have hstd : (stdGaussian (Vec d)).map (fun x => -x) = stdGaussian (Vec d) := by
    simpa using stdGaussian_map (LinearIsometryEquiv.neg ℝ : Vec d ≃ₗᵢ[ℝ] Vec d)
  let L : Vec d →L[ℝ] Vec d := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt cov)
  simp only [multivariateGaussian, zero_add]
  change ((stdGaussian (Vec d)).map L).map (fun x => -x) = (stdGaussian (Vec d)).map L
  calc
    ((stdGaussian (Vec d)).map L).map (fun x => -x) =
        (stdGaussian (Vec d)).map ((fun x => -x) ∘ L) :=
      Measure.map_map (by fun_prop) L.continuous.measurable
    _ = (stdGaussian (Vec d)).map (L ∘ fun x => -x) := by
      congr 1
      funext x
      exact (L.map_neg x).symm
    _ = (stdGaussian (Vec d)).map L := by
      rw [← Measure.map_map L.continuous.measurable (by fun_prop), hstd]

private theorem integral_even (i : Fin N) (shift : Vec d)
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    (∫ X, hullDist X (-shift) ∂(joint N cov)) = ∫ X, hullDist X shift ∂(joint N cov) := by
  have hneg : MeasurePreserving (fun X : Sample d N => -X) (joint N cov) (joint N cov) := by
    unfold joint
    exact measurePreserving_pi _ _ (fun _ => gaussian_neg cov)
  calc
    (∫ X, hullDist X (-shift) ∂(joint N cov)) =
        ∫ X, hullDist (-X) shift ∂(joint N cov) :=
      integral_congr_ae (Filter.Eventually.of_forall fun X => (hullDist_neg X shift).symm)
    _ = ∫ X, hullDist X shift ∂((joint N cov).map (fun X => -X)) :=
      (integral_map hneg.measurable.aemeasurable
        (hullDist_continuous i shift).aestronglyMeasurable).symm
    _ = _ := by rw [hneg.map_eq]

end OMA.P_mo_123556

open OMA.P_mo_123556 in
theorem OMA.solution : type_of% @OMA.S_mo_123556.main := by
  intro d N _ hN cov _ shift
  let i : Fin N := ⟨0, hN⟩
  have hint (s : Vec d) := hullDist_integrable i s cov
  refine ⟨hint 0, hint shift, ?_⟩
  have h := integral_mono ((hint 0).add (hint 0)) ((hint shift).add (hint (-shift)))
    (fun X => midpoint_bound i X shift)
  simp only [Pi.add_apply] at h
  rw [integral_add (hint 0) (hint 0), integral_add (hint shift) (hint (-shift)),
    integral_even i shift cov] at h
  linarith
