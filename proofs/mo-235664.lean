import OMAStatements.S_mo_235664
import Mathlib

namespace OMA.P_mo_235664

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

private abbrev derivedIdeal (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    LieIdeal K L := LieModule.lowerCentralSeries K L L 1

private theorem bracket_mem_derived (x y : L) : ⁅x, y⁆ ∈ derivedIdeal K L := by
  change ⁅x, y⁆ ∈ LieModule.lowerCentralSeries K L L 1
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

private theorem bracket_center_right {z : L} (hz : z ∈ LieAlgebra.center K L) (x : L) :
    ⁅x, z⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule K L L z).mp hz x

private theorem nilpotent_of_derivations_nilpotent [LieRing.IsNilpotent (LieDerivation K L L)] :
    LieRing.IsNilpotent L := by
  let adjoint := LieDerivation.ad K L
  have hRange : LieRing.IsNilpotent adjoint.range :=
    Function.Injective.lieAlgebra_isNilpotent (f := adjoint.range.incl) Subtype.val_injective
  apply LieAlgebra.nilpotent_of_nilpotent_quotient (I := adjoint.ker)
  · exact (LieDerivation.ad_ker_eq_center K L).le
  · exact adjoint.quotKerEquivRange.nilpotent_iff_equiv_nilpotent.mpr hRange

private theorem derived_sup_central_line_ne_top [LieRing.IsNilpotent L]
    (hInf : ¬ Module.Finite K L) {z : L} (hz : z ∈ LieAlgebra.center K L) :
    (derivedIdeal K L).toSubmodule ⊔ Submodule.span K {z} ≠ ⊤ := by
  intro hTop
  let W := derivedIdeal K L
  have hCenter : Submodule.span K {z} ≤ (LieAlgebra.center K L).toSubmodule :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)
  have hJoin : W ⊔ LieAlgebra.center K L = ⊤ := by
    rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.sup_toSubmodule,
      LieSubmodule.top_toSubmodule]
    exact top_unique (hTop.ge.trans (sup_le_sup_left hCenter _))
  have hBracketCenter : ⁅(⊤ : LieIdeal K L), LieAlgebra.center K L⁆ = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [LieSubmodule.lie_le_iff]
    intro x _ y hy
    rw [LieSubmodule.mem_bot]
    exact bracket_center_right hy x
  have hStable : ⁅(⊤ : LieIdeal K L), W⁆ = W := by
    calc
      ⁅(⊤ : LieIdeal K L), W⁆ = ⁅(⊤ : LieIdeal K L), W ⊔ LieAlgebra.center K L⁆ := by
        rw [LieSubmodule.lie_sup, hBracketCenter, sup_bot_eq]
      _ = W := by
        rw [hJoin]
        change _ = LieModule.lowerCentralSeries K L L 1
        rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
  have hSeries (n : ℕ) : LieModule.lowerCentralSeries K L L (n + 1) = W := by
    induction n with
    | zero => rfl
    | succ n ih => rw [LieModule.lowerCentralSeries_succ, ih, hStable]
  obtain ⟨n, hn⟩ := LieModule.IsNilpotent.nilpotent K L L
  have hle := LieModule.antitone_lowerCentralSeries K L L (Nat.le_succ n)
  rw [hSeries n, hn] at hle
  have hW : W = ⊥ := eq_bot_iff.mpr hle
  have hSpan : Submodule.span K ({z} : Set L) = ⊤ := by
    change W.toSubmodule ⊔ _ = ⊤ at hTop
    simpa [hW] using hTop
  apply hInf
  apply Module.Finite.of_surjective (Submodule.span K ({z} : Set L)).subtype
  exact fun x => ⟨⟨x, hSpan.symm ▸ Submodule.mem_top⟩, rfl⟩

private theorem annihilates_of_map_eq_bot (S : Submodule K L) (f : L →ₗ[K] K)
    (hf : S.map f = ⊥) {x : L} (hx : x ∈ S) : f x = 0 := by
  apply (Submodule.mem_bot K).mp
  rw [← hf]
  exact ⟨x, hx, rfl⟩

private def centralDerivation (z : L) (hz : z ∈ LieAlgebra.center K L)
    (f : L →ₗ[K] K) (hf : ∀ x y : L, f ⁅x, y⁆ = 0) : LieDerivation K L L :=
  ⟨f.smulRight z, by
    intro x y
    simp [LinearMap.smulRight_apply, hf, lie_smul, bracket_center_right hz]⟩

private theorem center_le_derived (hInf : ¬ Module.Finite K L)
    [LieRing.IsNilpotent (LieDerivation K L L)] [LieRing.IsNilpotent L] :
    LieAlgebra.center K L ≤ derivedIdeal K L := by
  intro z hz
  by_contra hzW
  let W := derivedIdeal K L
  obtain ⟨f₀, hf₀, hf₀W⟩ := W.toSubmodule.exists_dual_map_eq_bot_of_notMem hzW inferInstance
  let f : L →ₗ[K] K := (f₀ z)⁻¹ • f₀
  have hfz : f z = 1 := by simp [f, hf₀, smul_eq_mul]
  have hf (x y : L) : f ⁅x, y⁆ = 0 := by
    simp [f, annihilates_of_map_eq_bot W.toSubmodule f₀ hf₀W (bracket_mem_derived x y)]
  let S := W.toSubmodule ⊔ Submodule.span K ({z} : Set L)
  have hS : S < ⊤ := lt_top_iff_ne_top.mpr (derived_sup_central_line_ne_top hInf hz)
  obtain ⟨g, hg, hgS⟩ := S.exists_dual_map_eq_bot_of_lt_top hS inferInstance
  have hgz : g z = 0 :=
    annihilates_of_map_eq_bot S g hgS
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton z)))
  have hgb (x y : L) : g ⁅x, y⁆ = 0 :=
    annihilates_of_map_eq_bot S g hgS (Submodule.mem_sup_left (bracket_mem_derived x y))
  let P := centralDerivation z hz f hf
  let Q := centralDerivation z hz g hgb
  have hz0 : z ≠ 0 := fun h => hzW (h.symm ▸ W.zero_mem)
  have hQ : Q ≠ 0 := by
    intro h
    apply hg
    ext x
    have hx := LieDerivation.congr_fun h x
    change g x • z = 0 at hx
    exact (smul_eq_zero.mp hx).resolve_right hz0
  have hPQ : ⁅P, Q⁆ = Q := by
    ext x
    change f (g x • z) • z - g (f x • z) • z = g x • z
    simp [map_smul, hfz, hgz]
  obtain ⟨n, hn⟩ := LieModule.IsNilpotent.nilpotent K (LieDerivation K L L) (LieDerivation K L L)
  have hMem (i : ℕ) : Q ∈ LieModule.lowerCentralSeries K (LieDerivation K L L)
      (LieDerivation K L L) i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [LieModule.lowerCentralSeries_succ]
      exact hPQ ▸ LieSubmodule.lie_mem_lie (LieSubmodule.mem_top P) ih
  have hBottom := hMem n
  rw [hn, LieSubmodule.mem_bot] at hBottom
  exact hQ hBottom

private theorem derivation_nilpotent [LieRing.IsNilpotent (LieDerivation K L L)]
    (hCenter : LieAlgebra.center K L ≤ derivedIdeal K L) (D : LieDerivation K L L) :
    IsNilpotent D.toLinearMap := by
  obtain ⟨n, hn⟩ := LieModule.IsNilpotent.nilpotent K (LieDerivation K L L) (LieDerivation K L L)
  let adjoint := LieDerivation.ad K L
  have hMem (i : ℕ) (x : L) :
      adjoint (D^[i] x) ∈ LieModule.lowerCentralSeries K (LieDerivation K L L)
        (LieDerivation K L L) i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', LieModule.lowerCentralSeries_succ]
      rw [← LieDerivation.lie_der_ad_eq_ad_der]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top D) ih
  have hCenters (i : ℕ) (hi : n ≤ i) (x : L) : D^[i] x ∈ LieAlgebra.center K L := by
    have h := LieModule.antitone_lowerCentralSeries K (LieDerivation K L L)
      (LieDerivation K L L) hi (hMem i x)
    rw [hn, LieSubmodule.mem_bot] at h
    rw [← LieDerivation.ad_ker_eq_center, LieHom.mem_ker]
    exact h
  have hVanishing : (derivedIdeal K L).toSubmodule ≤ LinearMap.ker (D.toLinearMap ^ (2 * n)) := by
    change (LieModule.lowerCentralSeries K L L 1).toSubmodule ≤ _
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, y, _, rfl⟩
    change ⁅x, y⁆ ∈ LinearMap.ker (D.toLinearMap ^ (2 * n))
    rw [LinearMap.mem_ker, Module.End.pow_apply]
    change D^[2 * n] ⁅x, y⁆ = 0
    rw [LieDerivation.iterate_apply_lie]
    apply Finset.sum_eq_zero
    intro ij hij
    have hsum : ij.1 + ij.2 = 2 * n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hLarge : n ≤ ij.1 ∨ n ≤ ij.2 := by omega
    rcases hLarge with hi | hj
    · rw [← lie_skew (D^[ij.1] x) (D^[ij.2] y),
        bracket_center_right (hCenters _ hi x), neg_zero, nsmul_zero]
    · rw [bracket_center_right (hCenters _ hj y), nsmul_zero]
  refine ⟨2 * n + n, LinearMap.ext fun x => ?_⟩
  rw [pow_add, Module.End.mul_apply]
  have hx : (D.toLinearMap ^ n) x ∈ LieAlgebra.center K L := by
    rw [Module.End.pow_apply]
    exact hCenters n le_rfl x
  exact LinearMap.mem_ker.mp (hVanishing (hCenter hx))

end OMA.P_mo_235664

theorem OMA.solution : type_of% @OMA.S_mo_235664.main := by
  intro K L _ _ _ hInf hDer
  let : LieRing.IsNilpotent (LieDerivation K L L) := hDer
  let hL : LieRing.IsNilpotent L := OMA.P_mo_235664.nilpotent_of_derivations_nilpotent (K := K)
  refine ⟨hL, ?_⟩
  exact OMA.P_mo_235664.derivation_nilpotent (OMA.P_mo_235664.center_le_derived hInf)
