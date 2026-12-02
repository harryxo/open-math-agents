import OMAStatements.S_mo_365235
import Mathlib

namespace OMA.P_mo_365235

open Multiplicative
open scoped BigOperators

private theorem weighted_coeff_mul {k : Type*} {ι : Type*} [Field k] [DecidableEq ι]
    (c : Multiplicative (ι →₀ ℕ) →* k) (e : (ι →₀ ℕ) ≃+ (ι →₀ ℕ))
    (f g : MvPowerSeries ι k)
    (hf : ∀ a, c (ofAdd a) * MvPowerSeries.coeff a f =
      c (ofAdd (e a)) * MvPowerSeries.coeff (e a) f)
    (hg : ∀ a, c (ofAdd a) * MvPowerSeries.coeff a g =
      c (ofAdd (e a)) * MvPowerSeries.coeff (e a) g)
    (a : ι →₀ ℕ) :
    c (ofAdd a) * MvPowerSeries.coeff a (f * g) =
      c (ofAdd (e a)) * MvPowerSeries.coeff (e a) (f * g) := by
  simp only [MvPowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.prodCongr e.toEquiv e.toEquiv) ?_ ?_
  · intro b
    change b ∈ Finset.HasAntidiagonal.antidiagonal a ↔
      (e b.1, e b.2) ∈ Finset.HasAntidiagonal.antidiagonal (e a)
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, ← map_add, e.injective.eq_iff]
  · intro b hb
    have h : b.1 + b.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
    have he : e b.1 + e b.2 = e a := by rw [← map_add, h]
    change c (ofAdd a) * (MvPowerSeries.coeff b.1 f * MvPowerSeries.coeff b.2 g) =
      c (ofAdd (e a)) * (MvPowerSeries.coeff (e b.1) f * MvPowerSeries.coeff (e b.2) g)
    calc
      _ = (c (ofAdd b.1) * MvPowerSeries.coeff b.1 f) *
          (c (ofAdd b.2) * MvPowerSeries.coeff b.2 g) := by
        rw [← h, ofAdd_add, map_mul, mul_mul_mul_comm]
      _ = (c (ofAdd (e b.1)) * MvPowerSeries.coeff (e b.1) f) *
          (c (ofAdd (e b.2)) * MvPowerSeries.coeff (e b.2) g) := by
        rw [hf, hg]
      _ = _ := by
        rw [← he, ofAdd_add, map_mul]
        ac_rfl

private def seriesSubalgebra {k : Type*} {ι : Type*} [Field k]
    (c : Multiplicative (ι →₀ ℕ) →* k) (E : Set ((ι →₀ ℕ) ≃+ (ι →₀ ℕ))) :
    Subalgebra k (MvPowerSeries ι k) where
  carrier := {f | ∀ e ∈ E, ∀ a, c (ofAdd a) * MvPowerSeries.coeff a f =
    c (ofAdd (e a)) * MvPowerSeries.coeff (e a) f}
  add_mem' := by
    intro f g hf hg e he a
    change c (ofAdd a) * MvPowerSeries.coeff a (f + g) =
      c (ofAdd (e a)) * MvPowerSeries.coeff (e a) (f + g)
    rw [map_add, map_add, mul_add, mul_add, hf e he a, hg e he a]
  mul_mem' := by
    classical
    intro f g hf hg e he a
    exact weighted_coeff_mul c e f g (hf e he) (hg e he) a
  algebraMap_mem' := by
    classical
    intro r e _ a
    change c (ofAdd a) * MvPowerSeries.coeff a (MvPowerSeries.C r) =
      c (ofAdd (e a)) * MvPowerSeries.coeff (e a) (MvPowerSeries.C r)
    simp only [MvPowerSeries.coeff_C, e.map_eq_zero_iff]
    by_cases ha : a = 0 <;> simp [ha]

end OMA.P_mo_365235

theorem OMA.solution : type_of% @OMA.S_mo_365235.main := by
  intro k hk ι c E
  let A := OMA.P_mo_365235.seriesSubalgebra c E
  refine ⟨⟨A.comap (MvPolynomial.coeToMvPowerSeries.algHom k), ?_⟩, ⟨A, fun _ => Iff.rfl⟩⟩
  intro f
  change (MvPolynomial.coeToMvPowerSeries.algHom k f) ∈ A ↔ _
  change (∀ e ∈ E, ∀ a, c (Multiplicative.ofAdd a) *
      MvPowerSeries.coeff a (MvPolynomial.coeToMvPowerSeries.algHom k f) =
    c (Multiplicative.ofAdd (e a)) *
      MvPowerSeries.coeff (e a) (MvPolynomial.coeToMvPowerSeries.algHom k f)) ↔ _
  simp
