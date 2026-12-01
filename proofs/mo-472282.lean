import OMAStatements.S_mo_472282
import Mathlib

namespace OMA.P_mo_472282

open OMA.S_mo_472282
open scoped ContDiff Manifold

private abbrev Moments (n : ℕ) := ↥(momentMatrices (n + 1))
private abbrev Parameters (n : ℕ) := (Fin n → ℝ) × (Fin (n + 1) → ℝ)

private def domain (n : ℕ) : Set (Parameters n) :=
  {p | (∑ i, p.1 i) < 1 ∧ ∀ i, 0 < p.1 i}

private theorem domain_open (n : ℕ) : IsOpen (domain n) := by
  rw [domain, Set.setOf_and, Set.setOf_forall]
  refine IsOpen.inter (isOpen_lt ?_ continuous_const)
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_)
  · exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst
  · exact (continuous_apply i).comp continuous_fst

private def weights {n : ℕ} (a : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (1 - ∑ i, a i) a

private theorem weights_sum {n : ℕ} (a : Fin n → ℝ) : (∑ i, weights a i) = 1 := by
  rw [Fin.sum_univ_succ]
  simp [weights]

private theorem weights_pos {n : ℕ} (p : domain n) (i : Fin (n + 1)) :
    0 < weights p.val.1 i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [weights] using sub_pos.mpr p.property.1
  · simpa [weights] using p.property.2 j

private def synthesize {n : ℕ} (p : domain n) : Moments n :=
  ⟨fun k i => weights p.val.1 i * p.val.2 i ^ k,
    ⟨weights p.val.1, p.val.2, weights_sum _, weights_pos p, fun _ _ => rfl⟩⟩

private noncomputable def recover {n : ℕ} (M : Moments n) : Parameters n :=
  (fun i => M.val 0 i.succ, fun i => M.val 1 i / M.val 0 i)

private theorem recover_of_formula {n : ℕ} (M : Moments n) (c x : Fin (n + 1) → ℝ)
    (hc : ∀ i, 0 < c i) (hM : ∀ k i, M.val k i = c i * x i ^ k) :
    recover M = (fun i => c i.succ, x) := by
  apply Prod.ext
  · funext i
    change M.val 0 i.succ = c i.succ
    simp [hM]
  · funext i
    change M.val 1 i / M.val 0 i = x i
    rw [hM 1, hM 0, pow_zero, mul_one, pow_one]
    exact mul_div_cancel_left₀ _ (ne_of_gt (hc i))

private theorem recover_mem {n : ℕ} (M : Moments n) : recover M ∈ domain n := by
  obtain ⟨c, x, hsum, hc, hM⟩ := M.property
  rw [recover_of_formula M c x hc hM]
  change (∑ i : Fin n, c i.succ) < 1 ∧ ∀ i : Fin n, 0 < c i.succ
  rw [Fin.sum_univ_succ] at hsum
  exact ⟨by linarith [hc 0], fun i => hc i.succ⟩

private noncomputable def chartParameters {n : ℕ} (M : Moments n) : domain n :=
  ⟨recover M, recover_mem M⟩

private theorem synthesize_recover {n : ℕ} (M : Moments n) :
    synthesize (chartParameters M) = M := by
  obtain ⟨c, x, hsum, hc, hM⟩ := M.property
  have hw : weights (fun i : Fin n => c i.succ) = c := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.sum_univ_succ] at hsum
      simp only [weights, Fin.cons_zero]
      linarith
    · simp [weights]
  apply Subtype.ext
  funext k i
  change weights (recover M).1 i * (recover M).2 i ^ k = M.val k i
  rw [recover_of_formula M c x hc hM]
  change weights (fun j : Fin n => c j.succ) i * x i ^ k = M.val k i
  rw [hw, hM]

private theorem recover_synthesize {n : ℕ} (p : domain n) :
    chartParameters (synthesize p) = p := by
  apply Subtype.ext
  change recover (synthesize p) = p.val
  simpa [weights] using recover_of_formula (synthesize p)
    (weights p.val.1) p.val.2 (weights_pos p) (fun _ _ => rfl)

private theorem continuous_coordinate {n : ℕ} (k : ℕ) (i : Fin (n + 1)) :
    Continuous (fun M : Moments n => M.val k i) :=
  (continuous_apply i).comp ((continuous_apply k).comp continuous_subtype_val)

private theorem continuous_recover (n : ℕ) : Continuous (recover : Moments n → Parameters n) := by
  apply Continuous.prodMk
  · exact continuous_pi fun i => continuous_coordinate 0 i.succ
  · refine continuous_pi fun i => (continuous_coordinate 1 i).div (continuous_coordinate 0 i) ?_
    intro M
    obtain ⟨c, x, _, hc, hM⟩ := M.property
    simpa [hM] using ne_of_gt (hc i)

private theorem continuous_synthesize (n : ℕ) : Continuous (synthesize : domain n → Moments n) := by
  have hw (i : Fin (n + 1)) : Continuous (fun p : Parameters n => weights p.1 i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change Continuous (fun p : Parameters n => 1 - ∑ j, p.1 j)
      exact continuous_const.sub (continuous_finsetSum _ fun j _ =>
        (continuous_apply j).comp continuous_fst)
    · change Continuous (fun p : Parameters n => p.1 j)
      exact (continuous_apply j).comp continuous_fst
  refine (continuous_pi fun k => continuous_pi fun i => ?_).subtype_mk _
  exact ((hw i).comp continuous_subtype_val).mul
    (((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).pow k)

private noncomputable def parameterHomeomorph (n : ℕ) : Moments n ≃ₜ domain n where
  toFun := chartParameters
  invFun := synthesize
  left_inv := synthesize_recover
  right_inv := recover_synthesize
  continuous_toFun := (continuous_recover n).subtype_mk _
  continuous_invFun := continuous_synthesize n

private theorem moments_nonempty (n : ℕ) : Nonempty (Moments n) := by
  let c : Fin (n + 1) → ℝ := fun _ => ((n : ℝ) + 1)⁻¹
  have hp : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨⟨fun k i => c i * (0 : ℝ) ^ k, ⟨c, 0, ?_, ?_, fun _ _ => rfl⟩⟩⟩
  · simp [c, nsmul_eq_mul, Nat.cast_succ, ne_of_gt hp]
  · intro i
    exact inv_pos.mpr hp

theorem smooth_moments (n : ℕ) :
    ∃ c : ChartedSpace (Model n) (Moments n),
      letI := c
      IsManifold (𝓘(ℝ, Model n)) ∞ (Moments n) := by
  have hdim : n + (n + 1) = 2 * n + 1 := by omega
  let e : Parameters n ≃ₜ Model n := (Fin.appendHomeomorph n (n + 1)).trans
    ((Homeomorph.piCongrLeft (Y := fun _ => ℝ) (finCongr hdim)).trans
      (PiLp.homeomorph 2 (fun _ => ℝ)).symm)
  let f : Moments n → Model n := fun M => e (parameterHomeomorph n M).val
  have hf : Topology.IsOpenEmbedding f :=
    e.isOpenEmbedding.comp ((domain_open n).isOpenEmbedding_subtypeVal.comp
      (parameterHomeomorph n).isOpenEmbedding)
  letI : Nonempty (Moments n) := moments_nonempty n
  letI : ChartedSpace (Model n) (Moments n) := hf.singletonChartedSpace
  letI : HasGroupoid (Moments n) (contDiffGroupoid ∞ (𝓘(ℝ, Model n))) :=
    hf.singleton_hasGroupoid _
  exact ⟨inferInstance, IsManifold.mk' _ _ _⟩

end OMA.P_mo_472282

theorem OMA.solution : type_of% @OMA.S_mo_472282.main := by
  exact OMA.P_mo_472282.smooth_moments
