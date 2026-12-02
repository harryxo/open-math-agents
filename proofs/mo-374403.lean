import OMAStatements.S_mo_374403
import Mathlib

namespace OMA.P_mo_374403

noncomputable section

variable {G : Type*} [AddCommGroup G]

private def transition (φ : G →+ G) (i j : ℕ) (_ : i ≤ j) : G →ₗ[ℤ] G :=
  φ.toIntLinearMap ^ (j - i)

private theorem transition_apply (φ : G →+ G) {i j : ℕ} (h : i ≤ j) (x : G) :
    transition φ i j h x = (φ^[j - i]) x :=
  Module.End.pow_apply _ _ _

private instance (φ : G →+ G) :
    DirectedSystem (fun _ : ℕ => G) (transition φ · · ·) where
  map_self i x := by simp [transition_apply]
  map_map {k j i} hij hjk x := by
    simp only [transition_apply, ← Function.iterate_add_apply]
    congr 2
    omega

private abbrev Limit (φ : G →+ G) :=
  DirectLimit (fun _ : ℕ => G) (transition φ)

private def stage (φ : G →+ G) (n : ℕ) : G →+ Limit φ :=
  (DirectLimit.Module.of ℤ ℕ (fun _ => G) (transition φ) n).toAddMonoidHom

private theorem stage_succ (φ : G →+ G) (n : ℕ) (x : G) :
    stage φ (n + 1) (φ x) = stage φ n x := by
  have h := DirectLimit.Module.of_f (R := ℤ) (G := fun _ : ℕ => G)
    (f := transition φ) (i := n) (j := n + 1) (hij := Nat.le_succ n) (x := x)
  simpa [stage, transition_apply] using h

private def limitLift {H : Type*} [AddCommGroup H] (φ : G →+ G)
    (g : ℕ → G →+ H) (hg : ∀ n x, g (n + 1) (φ x) = g n x) : Limit φ →+ H :=
  (DirectLimit.Module.lift ℤ ℕ (fun _ => G) (transition φ)
    (fun n => (g n).toIntLinearMap) (by
      intro i j hij x
      simp only [AddMonoidHom.coe_toIntLinearMap, transition_apply]
      induction j, hij using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        rw [show j + 1 - i = (j - i) + 1 by omega,
          Function.iterate_succ_apply', hg, ih])).toAddMonoidHom

private theorem limitLift_stage {H : Type*} [AddCommGroup H] (φ : G →+ G)
    (g : ℕ → G →+ H) (hg : ∀ n x, g (n + 1) (φ x) = g n x) (n : ℕ) (x : G) :
    limitLift φ g hg (stage φ n x) = g n x := rfl

private def forward (φ : G →+ G) : Limit φ →+ Limit φ :=
  limitLift φ (fun n => (stage φ n).comp φ) (fun n x => stage_succ φ n (φ x))

private def backward (φ : G →+ G) : Limit φ →+ Limit φ :=
  limitLift φ (fun n => stage φ (n + 1)) (fun n x => stage_succ φ (n + 1) x)

private theorem forward_stage (φ : G →+ G) (n : ℕ) (x : G) :
    forward φ (stage φ n x) = stage φ n (φ x) := rfl

private theorem backward_stage (φ : G →+ G) (n : ℕ) (x : G) :
    backward φ (stage φ n x) = stage φ (n + 1) x := rfl

variable [TopologicalSpace G]

/-- The finest additive group topology for which all stage maps are continuous. -/
private def limitTopology (φ : G →+ G) : AddGroupTopology (Limit φ) :=
  ⨆ n : ℕ, AddGroupTopology.coinduced (stage φ n)

private instance (φ : G →+ G) : TopologicalSpace (Limit φ) :=
  (limitTopology φ).toTopologicalSpace

private instance (φ : G →+ G) : IsTopologicalAddGroup (Limit φ) :=
  (limitTopology φ).toIsTopologicalAddGroup

private theorem continuous_stage (φ : G →+ G) (n : ℕ) : Continuous (stage φ n) :=
  continuous_iff_coinduced_le.mpr
    ((continuous_iff_coinduced_le.mp (AddGroupTopology.coinduced_continuous (stage φ n))).trans
      (AddGroupTopology.toTopologicalSpace_le.mpr (le_iSup
        (fun k : ℕ => AddGroupTopology.coinduced (stage φ k)) n)))

private theorem continuous_limitHom {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] (φ : G →+ G) (g : Limit φ →+ H)
    (h : ∀ n, Continuous (g ∘ stage φ n)) : Continuous g := by
  apply continuous_iff_le_induced.mpr
  let t : AddGroupTopology (Limit φ) :=
    ⟨TopologicalSpace.induced g inferInstance, topologicalAddGroup_induced g⟩
  change (limitTopology φ).toTopologicalSpace ≤ t.toTopologicalSpace
  apply AddGroupTopology.toTopologicalSpace_le.mpr
  apply iSup_le
  intro n
  apply sInf_le
  exact continuous_iff_coinduced_le.mp (continuous_induced_rng.mpr (h n))

private theorem continuous_forward (φ : G →+ G) (hφ : Continuous φ) :
    Continuous (forward φ) := by
  apply continuous_limitHom
  intro n
  simpa only [Function.comp_def, forward_stage] using (continuous_stage φ n).comp hφ

private theorem continuous_backward (φ : G →+ G) : Continuous (backward φ) := by
  apply continuous_limitHom
  intro n
  simpa only [Function.comp_def, backward_stage] using continuous_stage φ (n + 1)

private def descend {A H : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [AddCommGroup H] [TopologicalSpace H] [T0Space H]
    (f : A →+ H) (hf : Continuous f) : ContinuousAddMonoidHom (SeparationQuotient A) H :=
  SeparationQuotient.liftContinuousAddMonoidHom ⟨f, hf⟩ (fun _ _ h => (h.map hf).eq)

private abbrev HausdorffLimit (φ : G →+ G) := SeparationQuotient (Limit φ)

private def quotient (φ : G →+ G) : Limit φ →+ HausdorffLimit φ :=
  SeparationQuotient.mkAddMonoidHom

private theorem continuous_quotient (φ : G →+ G) : Continuous (quotient φ) :=
  SeparationQuotient.continuous_mk

private theorem surjective_quotient (φ : G →+ G) : Function.Surjective (quotient φ) :=
  SeparationQuotient.surjective_mk

private def shift (φ : G →+ G) (hφ : Continuous φ) : HausdorffLimit φ ≃+ HausdorffLimit φ where
  toFun := descend ((quotient φ).comp (forward φ))
    ((continuous_quotient φ).comp (continuous_forward φ hφ))
  invFun := descend ((quotient φ).comp (backward φ))
    ((continuous_quotient φ).comp (continuous_backward φ))
  map_add' := map_add (descend ((quotient φ).comp (forward φ))
    ((continuous_quotient φ).comp (continuous_forward φ hφ)))
  left_inv := by
    intro y
    obtain ⟨z, rfl⟩ := surjective_quotient φ y
    induction z using DirectLimit.induction with | _ n x
    change quotient φ (backward φ (forward φ (stage φ n x))) = quotient φ (stage φ n x)
    rw [forward_stage, backward_stage, stage_succ]
  right_inv := by
    intro y
    obtain ⟨z, rfl⟩ := surjective_quotient φ y
    induction z using DirectLimit.induction with | _ n x
    change quotient φ (forward φ (backward φ (stage φ n x))) = quotient φ (stage φ n x)
    rw [backward_stage, forward_stage, stage_succ]

private theorem shift_stage (φ : G →+ G) (hφ : Continuous φ) (n : ℕ) (x : G) :
    shift φ hφ (quotient φ (stage φ n x)) = quotient φ (stage φ n (φ x)) := rfl

private theorem continuous_shift (φ : G →+ G) (hφ : Continuous φ) :
    Continuous (shift φ hφ) :=
  (descend ((quotient φ).comp (forward φ))
    ((continuous_quotient φ).comp (continuous_forward φ hφ))).continuous

private theorem continuous_shift_symm (φ : G →+ G) (hφ : Continuous φ) :
    Continuous (shift φ hφ).symm :=
  (descend ((quotient φ).comp (backward φ))
    ((continuous_quotient φ).comp (continuous_backward φ))).continuous

end

end OMA.P_mo_374403

open OMA.P_mo_374403 in
theorem OMA.solution : type_of% @OMA.S_mo_374403.main := by
  intro G _ _ _ _ _ φ hφ
  let ι := (quotient φ).comp (stage φ 0)
  refine ⟨HausdorffLimit φ, inferInstance, inferInstance, inferInstance, inferInstance,
    shift φ hφ, ι, continuous_shift φ hφ, continuous_shift_symm φ hφ,
    (continuous_quotient φ).comp (continuous_stage φ 0), fun _ => rfl, ?_⟩
  intro H _ _ _ _ τ _ hτinv f hf hcomm
  let g : ℕ → G →+ H := fun n =>
    ((τ.symm.toAddMonoidHom.toIntLinearMap ^ n).toAddMonoidHom).comp f
  have hg_apply (n : ℕ) (x : G) : g n x = (τ.symm^[n]) (f x) :=
    Module.End.pow_apply _ _ _
  have hg (n : ℕ) (x : G) : g (n + 1) (φ x) = g n x := by
    rw [hg_apply, hg_apply, Function.iterate_succ_apply, hcomm, τ.symm_apply_apply]
  let g₀ := limitLift φ g hg
  have hg₀ : Continuous g₀ := by
    apply continuous_limitHom
    intro n
    simpa only [Function.comp_def, g₀, limitLift_stage, hg_apply] using (hτinv.iterate n).comp hf
  let lift := descend g₀ hg₀
  have hlift (n : ℕ) (x : G) :
      lift (quotient φ (stage φ n x)) = (τ.symm^[n]) (f x) := by
    change limitLift φ g hg (stage φ n x) = _
    rw [limitLift_stage, hg_apply]
  refine ⟨lift.toAddMonoidHom, ⟨lift.continuous, hlift 0, ?_⟩, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := surjective_quotient φ y
    induction z using DirectLimit.induction with | _ n x
    change lift (shift φ hφ (quotient φ (stage φ n x))) = τ (lift (quotient φ (stage φ n x)))
    rw [shift_stage, hlift, hlift, hcomm]
    cases n with
    | zero => rfl
    | succ n =>
      rw [Function.iterate_succ_apply, τ.symm_apply_apply,
        Function.iterate_succ_apply', τ.apply_symm_apply]
  · rintro k ⟨_, hk, hkcomm⟩
    ext y
    obtain ⟨z, rfl⟩ := surjective_quotient φ y
    induction z using DirectLimit.induction with | _ n x
    change k (quotient φ (stage φ n x)) = lift (quotient φ (stage φ n x))
    rw [hlift]
    induction n with
    | zero => exact hk x
    | succ n ih =>
      apply τ.injective
      rw [Function.iterate_succ_apply', τ.apply_symm_apply, ← hkcomm, shift_stage, stage_succ]
      exact ih
