import OMAStatements.S_mo_422230
import Mathlib

namespace OMA.P_mo_422230

open scoped RingTheory

private theorem unit_of_injective {K A M : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module Aᵐᵒᵖ M] [IsScalarTower K Aᵐᵒᵖ M]
    [FiniteDimensional K M] (f : Module.End Aᵐᵒᵖ M) (hf : Function.Injective f) : IsUnit f := by
  exact (Module.End.isUnit_iff f).mpr
    ⟨hf, LinearMap.surjective_of_injective (f := f.restrictScalars K) hf⟩

private theorem nilpotent_of_nonunit {K A M : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module Aᵐᵒᵖ M] [IsScalarTower K Aᵐᵒᵖ M]
    [FiniteDimensional K M]
    (hind : ∀ S T : Submodule Aᵐᵒᵖ M, IsCompl S T → S = ⊥ ∨ T = ⊥)
    (f : Module.End Aᵐᵒᵖ M) (hf : ¬ IsUnit f) : IsNilpotent f := by
  let : IsArtinian Aᵐᵒᵖ M := isArtinian_of_tower K inferInstance
  let : IsNoetherian Aᵐᵒᵖ M := isNoetherian_of_tower K inferInstance
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp f.eventually_isCompl_ker_pow_range_pow
  rcases hind _ _ (hn (n + 1) (Nat.le_succ n)) with hker | hrange
  · have hpow : Function.Injective (f ^ (n + 1)) := LinearMap.ker_eq_bot.mp hker
    have hinj := Module.End.injective_of_iterate_injective (Nat.succ_ne_zero n) hpow
    exact False.elim (hf (unit_of_injective (K := K) f hinj))
  · exact ⟨n + 1, LinearMap.range_eq_bot.mp hrange⟩

private theorem mem_radical_iff_nilpotent {K A M : Type*} [Field K] [Ring A]
    [Algebra K A] [AddCommGroup M] [Module K M] [Module Aᵐᵒᵖ M]
    [IsScalarTower K Aᵐᵒᵖ M] [FiniteDimensional K M] [Nontrivial M]
    (hind : ∀ S T : Submodule Aᵐᵒᵖ M, IsCompl S T → S = ⊥ ∨ T = ⊥)
    (f : Module.End Aᵐᵒᵖ M) : f ∈ Ring.jacobson (Module.End Aᵐᵒᵖ M) ↔ IsNilpotent f := by
  constructor
  · intro hf
    refine nilpotent_of_nonunit (K := K) hind f fun hu => ?_
    exact (Ring.jacobson_lt_top _).ne (Ideal.eq_top_of_isUnit_mem _ hf hu)
  · intro hf
    rw [← Ideal.jacobson_bot]
    refine Ideal.mem_jacobson_iff.mpr fun g => ?_
    have hgu : ¬ IsUnit (g * f) := by
      intro hu
      have hgf : Function.Injective (g ∘ f) := ((Module.End.isUnit_iff (g * f)).mp hu).1
      have hinj : Function.Injective f := Function.Injective.of_comp (f := ⇑g) hgf
      exact hf.not_isUnit (unit_of_injective (K := K) f hinj)
    have hu := (nilpotent_of_nonunit (K := K) hind (g * f) hgu).isUnit_add_one
    refine ⟨↑hu.unit⁻¹, ?_⟩
    rw [Ideal.mem_bot, mul_assoc, ← mul_add_one, hu.val_inv_mul, sub_self]

end OMA.P_mo_422230

open OMA.S_mo_422230

theorem OMA.solution : type_of% @OMA.S_mo_422230.main := by
  intro K A M field ring algebra finiteA addGroup rightModule baseModule scalarTower
    commutingScalars finiteM nonzeroModule hind r s radicalBasis socleBasis
  constructor
  · intro h i j
    let f : Module.End Aᵐᵒᵖ M := radicalBasis i
    have hf : f ∈ Ring.jacobson (Module.End Aᵐᵒᵖ M) := (radicalBasis i).property
    exact h f ((OMA.P_mo_422230.mem_radical_iff_nilpotent (K := K) hind f).mp hf)
      (socleBasis j).property
  · intro h f hf x hx
    let S := (moduleSocle Aᵐᵒᵖ M).restrictScalars K
    let J := (Ring.jacobson (Module.End Aᵐᵒᵖ M)).restrictScalars K
    have hRadical : f ∈ J :=
      (OMA.P_mo_422230.mem_radical_iff_nilpotent (K := K) hind f).mpr hf
    have hEval (i : Fin r) : (radicalBasis i : Module.End Aᵐᵒᵖ M) x = 0 := by
      let act : S →ₗ[K] M :=
        ((radicalBasis i : Module.End Aᵐᵒᵖ M).restrictScalars K).comp S.subtype
      have hAct : act = 0 := socleBasis.ext fun j => h i j
      exact LinearMap.congr_fun hAct ⟨x, hx⟩
    let eval : J →ₗ[K] M := (LinearMap.applyₗ' K x).comp J.subtype
    have hZero : eval = 0 := radicalBasis.ext hEval
    exact LinearMap.congr_fun hZero ⟨f, hRadical⟩
