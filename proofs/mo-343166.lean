import OMAStatements.S_mo_343166
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_343166.main := by
  intro μ _
  have hmeas : Measurable (fun p : unitInterval × unitInterval => edist p.1 p.2) := by
    fun_prop
  constructor
  · intro h
    let Coupling := {ν : Measure (unitInterval × unitInterval) //
      ν.map Prod.fst = μ ∧ ν.map Prod.snd = μ}
    let independent : Coupling := ⟨μ.prod μ, by simp, by simp⟩
    have hcost : (∫⁻ p, edist p.1 p.2 ∂independent.1) ≤ OMA.S_mo_343166.maximalSelfCost μ := by
      unfold OMA.S_mo_343166.maximalSelfCost
      exact le_iSup (fun ν : Coupling => ∫⁻ p, edist p.1 p.2 ∂ν.1) independent
    have hzero : (∫⁻ p, edist p.1 p.2 ∂μ.prod μ) = 0 :=
      le_antisymm (hcost.trans_eq h) zero_le
    have hae : ∀ᵐ p ∂μ.prod μ, p.1 = p.2 := by
      filter_upwards [(lintegral_eq_zero_iff hmeas).1 hzero] with p hp
      exact edist_eq_zero.mp hp
    obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod hae).exists
    have hrestrict : μ.restrict {x} = μ := by
      apply Measure.restrict_eq_self_of_ae_mem
      filter_upwards [hx] with y hy
      exact Set.mem_singleton_iff.mpr hy.symm
    have hmass : μ {x} = 1 := by
      rw [← Measure.restrict_apply_univ, hrestrict, measure_univ]
    exact ⟨x, by rw [← hrestrict, Measure.restrict_singleton, hmass, one_smul]⟩
  · rintro ⟨x, rfl⟩
    unfold OMA.S_mo_343166.maximalSelfCost
    refine le_antisymm (iSup_le ?_) zero_le
    intro π
    have hsingleton : MeasurableSet {y : unitInterval | y = x} := measurableSet_singleton x
    have hx : ∀ᵐ y ∂Measure.dirac x, y = x := (ae_dirac_iff hsingleton).2 rfl
    have hfst : ∀ᵐ p ∂π.1, p.1 = x := by
      refine (ae_map_iff measurable_fst.aemeasurable hsingleton).1 ?_
      rwa [π.2.1]
    have hsnd : ∀ᵐ p ∂π.1, p.2 = x := by
      refine (ae_map_iff measurable_snd.aemeasurable hsingleton).1 ?_
      rwa [π.2.2]
    apply le_of_eq
    apply (lintegral_eq_zero_iff hmeas).2
    filter_upwards [hfst, hsnd] with p hp hq
    simp [hp, hq]
