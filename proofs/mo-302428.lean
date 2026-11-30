import OMAStatements.S_mo_302428
import Mathlib

namespace OMA.P_mo_302428

open Polynomial

open scoped BigOperators Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem ker_prod_le_eigenspaces (T : Module.End K V) (s : Finset K) :
    LinearMap.ker (aeval T (∏ a ∈ s, (X - C a))) ≤ ⨆ a : K, T.eigenspace a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, map_one]
      change LinearMap.ker (LinearMap.id : V →ₗ[K] V) ≤ _
      exact LinearMap.ker_id.le.trans bot_le
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, ← Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime]
      · apply sup_le _ ih
        simpa [Module.End.eigenspace_def, Algebra.algebraMap_eq_smul_one] using
          (le_iSup (fun a : K => T.eigenspace a) a)
      · apply IsCoprime.prod_right
        intro b hb
        have hab : a ≠ b := by
          intro heq
          subst b
          exact ha hb
        exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit

private theorem ker_le_eigenspaces (T : Module.End K V) {q : K[X]}
    (hm : q.Monic) (hs : q.Splits) (hf : Squarefree q) :
    LinearMap.ker (aeval T q) ≤ ⨆ a : K, T.eigenspace a := by
  classical
  have hn : q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    rw [count_roots]
    by_contra! h
    have hd := (pow_dvd_pow (X - C a) (show 2 ≤ q.rootMultiplicity a by omega)).trans
      (q.pow_rootMultiplicity_dvd a)
    exact not_isUnit_X_sub_C a (hf _ (by simpa only [pow_two] using hd))
  have heq : (∏ a ∈ q.roots.toFinset, (X - C a)) = q := by
    conv_rhs => rw [hs.eq_prod_roots_of_monic hm]
    change (q.roots.toFinset.val.map (fun a => X - C a)).prod =
      (q.roots.map (fun a => X - C a)).prod
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
  rw [← heq]
  exact ker_prod_le_eigenspaces T _

private theorem exists_split_squarefree_annihilator [FiniteDimensional K V] (T : Module.End K V)
    (h : (⨆ a : K, T.eigenspace a) = ⊤) :
    ∃ q : K[X], q.Splits ∧ Squarefree q ∧ aeval T q = 0 := by
  classical
  let roots := (minpoly K T).roots.toFinset
  let q : K[X] := ∏ a ∈ roots, (X - C a)
  have hsep : q.Separable := separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ e => e)
  refine ⟨q, Splits.prod (fun a _ => Splits.X_sub_C (a : K)), hsep.squarefree, ?_⟩
  apply LinearMap.ker_eq_top.mp
  rw [eq_top_iff, ← h]
  apply iSup_le
  intro a v hv
  rw [LinearMap.mem_ker]
  by_cases ha : T.HasEigenvalue a
  · have hm : minpoly K T ≠ 0 :=
      minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)
    have hmem : a ∈ roots :=
      Multiset.mem_toFinset.mpr ((mem_roots hm).mpr (Module.End.isRoot_of_hasEigenvalue ha))
    have hd : (X - C a) ∣ q :=
      Finset.dvd_prod_of_mem (fun b : K => X - C b) hmem
    have hz : q.eval a = 0 := dvd_iff_isRoot.mp hd
    rw [T.aeval_apply_of_mem_apply_eq_smul (Module.End.mem_eigenspace_iff.mp hv), hz, zero_smul]
  · have he : T.eigenspace a = ⊥ := not_ne_iff.mp ha
    simp [he] at hv
    simp [hv]

end OMA.P_mo_302428

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_302428.main := by
  classical
  intro K V ι _ _ _ _ T b p hmonic hp
  letI : DecidableEq K := Classical.decEq K
  letI : FiniteDimensional K V := b.finiteDimensional_of_finite
  have hT : IsIntegral K T := Algebra.IsIntegral.isIntegral T
  constructor
  · apply dvd_antisymm_of_normalize_eq
      (minpoly.monic hT).normalize_eq_self
      (Finset.normalize_lcm (s := Finset.univ) (f := p))
    · apply minpoly.dvd
      apply b.ext
      intro i
      simpa using (hp i _).mp (Finset.dvd_lcm (f := p) (Finset.mem_univ i))
    · exact Finset.lcm_dvd fun i _ => (hp i _).mpr (by simp)
  · constructor
    · intro h i
      obtain ⟨q, hs, hf, hq⟩ := OMA.P_mo_302428.exists_split_squarefree_annihilator T h
      have hd : p i ∣ q := (hp i q).mpr (by simp [hq])
      exact ⟨hs.of_dvd hf.ne_zero hd, hf.squarefree_of_dvd hd⟩
    · intro h
      rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact OMA.P_mo_302428.ker_le_eigenspaces T (hmonic i) (h i).1 (h i).2
        (LinearMap.mem_ker.mpr ((hp i _).mp dvd_rfl))
