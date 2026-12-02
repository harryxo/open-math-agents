import OMAStatements.S_mo_352373
import Mathlib

open OMA.S_mo_352373
open scoped TensorProduct

namespace OMA.P_mo_352373

theorem average_eq_sum {G U : Type*} [Group G] [Fintype G] [AddCommGroup U] [Module ℂ U]
    (R : Representation ℂ G U) [Invertible (Fintype.card G : ℂ)] :
    R.averageMap = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, R g := by
  simp only [Representation.averageMap, GroupAlgebra.average, invOf_eq_inv, map_smul,
    map_sum, Representation.asAlgebraHom_of]

theorem average_mul {G U : Type*} [Group G] [Fintype G] [AddCommGroup U] [Module ℂ U]
    (R : Representation ℂ G U) [Invertible (Fintype.card G : ℂ)] (g : G) :
    R.averageMap * R g = R.averageMap := by
  rw [average_eq_sum, smul_mul_assoc, Finset.sum_mul]
  simp only [← map_mul]
  exact congrArg ((Fintype.card G : ℂ)⁻¹ • ·)
    ((Group.mulRight_bijective g).sum_comp R)

end OMA.P_mo_352373

open OMA.P_mo_352373

theorem OMA.solution : type_of% @OMA.S_mo_352373.main := by
  intro m n h V W _ _ _ _ _ _ ρ η _ _
  dsimp only
  let R : Representation ℂ (Equiv.Perm (Fin n)) (V ⊗[ℂ] W) :=
    (ρ.tprod η).comp (initialPerm h)
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  letI := invertibleOfNonzero hc
  let p := R.isProj_averageMap.codRestrict
  refine ⟨p, ⟨R.isProj_averageMap.codRestrict_apply_cod, ?_, ?_⟩, ?_⟩
  · intro i j x
    apply Subtype.ext
    change R.averageMap (R (Equiv.swap i j) x) = R.averageMap x
    exact LinearMap.congr_fun (average_mul R (Equiv.swap i j)) x
  · intro σ τ
    let A := TensorProduct.map (ρ σ) (η τ)
    have hsum :
        (∑ π : Equiv.Perm (Fin n), R π) =
          (Fintype.card (Equiv.Perm (Fin n)) : ℂ) • R.averageMap := by
      rw [average_eq_sum, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hcard : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    calc
      _ = LinearMap.trace ℂ (V ⊗[ℂ] W) ((∑ π : Equiv.Perm (Fin n), R π) * A) := by
        rw [Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun π _ => ?_
        change _ = LinearMap.trace ℂ (V ⊗[ℂ] W)
          (TensorProduct.map (ρ (initialPerm h π)) (η (initialPerm h π)) *
            TensorProduct.map (ρ σ) (η τ))
        simpa only [Representation.character, map_mul, TensorProduct.map_mul] using
          (LinearMap.trace_tensorProduct' (ρ (initialPerm h π * σ))
            (η (initialPerm h π * τ))).symm
      _ = (n.factorial : ℂ) *
          LinearMap.trace ℂ R.invariants (p.comp (A.comp R.invariants.subtype)) := by
        rw [hsum, smul_mul_assoc, map_smul, smul_eq_mul]
        refine congrArg₂ (· * ·) (congrArg (fun k : ℕ => (k : ℂ)) hcard) ?_
        change LinearMap.trace ℂ (V ⊗[ℂ] W) ((R.invariants.subtype.comp p).comp A) = _
        simpa only [LinearMap.comp_assoc] using
          (LinearMap.trace_comp_comm' (p.comp A) R.invariants.subtype)
  · rintro q ⟨hqId, hqSwap, _⟩
    have hq (π : Equiv.Perm (Fin n)) : ∀ x, q (R π x) = q x := by
      induction π using Equiv.Perm.swap_induction_on with
      | one => simp
      | swap_mul π i j _ ih =>
        intro x
        rw [map_mul, Module.End.mul_apply]
        exact (hqSwap i j (R π x)).trans (ih x)
    apply LinearMap.ext
    intro x
    calc
      q x = q (R.averageMap x) := by
        rw [average_eq_sum, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum]
        simp only [hq, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
          smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = p x := hqId (p x)
