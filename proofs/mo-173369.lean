import OMAStatements.S_mo_173369
import Mathlib

namespace OMA.P_mo_173369

open Polynomial PowerSeries

theorem flat_mv (R : Type*) [CommRing R] [IsNoetherianRing R] :
    Module.Flat (MvPolynomial PUnit R) (MvPowerSeries PUnit R) :=
  Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv PUnit R).toLinearEquiv

theorem algebraMap_eq (R : Type*) [CommRing R] :
    algebraMap R[X] R⟦X⟧ =
      (algebraMap (MvPolynomial PUnit R) (MvPowerSeries PUnit R)).comp
        (MvPolynomial.uniqueAlgEquiv R PUnit).symm.toRingEquiv.toRingHom := by
  refine RingHom.ext fun p => ?_
  have h := (MvPolynomial.toMvPowerSeries_pUnitAlgEquiv
    (f := (MvPolynomial.uniqueAlgEquiv R PUnit).symm p))
  simp only [AlgEquiv.apply_symm_apply] at h
  rw [RingHom.comp_apply]
  first
  | exact h.symm
  | (simp only [MvPolynomial.algebraMap_apply, PowerSeries.algebraMap_apply'] at *; exact h.symm)
  | (simp at h ⊢; exact h.symm)
  | (simp at h ⊢; simp [h])

theorem flat (R : Type*) [CommRing R] [IsNoetherianRing R] : Module.Flat R[X] R⟦X⟧ := by
  have h2 : (algebraMap (MvPolynomial PUnit R) (MvPowerSeries PUnit R)).Flat :=
    RingHom.flat_algebraMap_iff.mpr (flat_mv R)
  have h3 : ((MvPolynomial.uniqueAlgEquiv R PUnit).symm.toRingEquiv.toRingHom).Flat :=
    RingHom.Flat.of_bijective (MvPolynomial.uniqueAlgEquiv R PUnit).symm.toRingEquiv.bijective
  rw [← RingHom.flat_algebraMap_iff, algebraMap_eq]
  exact RingHom.Flat.comp h3 h2

end OMA.P_mo_173369

theorem OMA.solution : type_of% @OMA.S_mo_173369.main := by
  intro R _ _
  exact OMA.P_mo_173369.flat R
