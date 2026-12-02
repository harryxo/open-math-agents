import OMAStatements.S_mo_321209
import Mathlib

open scoped TensorProduct

namespace OMA.P_mo_321209

private theorem trivialTensor {R L M N : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    [LieModule.IsTrivial L M] [LieModule.IsTrivial L N] :
    LieModule.IsTrivial L (M ⊗[R] N) := by
  constructor
  intro x tensor
  induction tensor using TensorProduct.induction_on with
  | zero => exact lie_zero x
  | tmul m n => simp [TensorProduct.LieModule.lie_tmul_right, trivial_lie_zero]
  | add s t hs ht => simp [lie_add, hs, ht]

end OMA.P_mo_321209

open OMA.P_mo_321209 in
theorem OMA.solution : type_of% @OMA.S_mo_321209.main := by
  let L := ℂ × ℂ
  letI : LieRing L := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ L := LieAlgebra.ofAssociativeAlgebra
  letI : LieModule.IsTrivial L L := ⟨fun x y => by
    change x * y - y * x = 0
    rw [mul_comm x y, sub_self]⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro hSemisimple
    letI : LieAlgebra.IsSemisimple ℂ L := hSemisimple
    have hFaithful := (LieModule.isFaithful_iff' ℂ L L).mp inferInstance
    have hZero : ((1, 0) : L) = 0 := hFaithful _ (fun y => trivial_lie_zero L L _ y)
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (congrArg Prod.fst hZero)
  · letI : LieModule.IsTrivial L (L ⊗[ℂ] L) := trivialTensor
    have hTrivial : LieModule.IsTrivial L (L ⊗[ℂ] (L ⊗[ℂ] L)) := trivialTensor
    rw [(LieModule.isTrivial_iff_max_triv_eq_top ℂ L _).mp hTrivial]
    change Module.finrank ℂ (⊤ : Submodule ℂ (L ⊗[ℂ] (L ⊗[ℂ] L))) = 8
    rw [finrank_top]
    norm_num [L, Module.finrank_tensorProduct, Module.finrank_prod]
