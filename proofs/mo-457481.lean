import OMAStatements.S_mo_457481
import Mathlib

namespace OMA.P_mo_457481

open OMA.S_mo_457481
open Set

-- A bump translation by a vector in the kernel of q preserves that coordinate.
-- Its displacement has Lipschitz constant at most one half.
private theorem locallyMove (p : Plane) (r : ℝ) (hr : 0 < r)
    (q : Plane →ₗ[ℝ] ℝ) (v : Plane) (hv : ‖v‖ = 1) (hq : q v = 0) :
    ∃ f : Plane ≃ₜ Plane, f p ≠ p ∧
      (∀ x ∉ Metric.ball p r, f x = x) ∧ ∀ x, q (f x) = q x := by
  let bump : Plane → ℝ := fun x => max (r - dist x p) 0
  have hlip : LipschitzWith 1 bump := by
    have hdist : LipschitzWith 1 (fun x : Plane => r - dist x p) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      have h := (LipschitzWith.dist_left p).dist_le_mul x y
      rw [Real.dist_eq] at h ⊢
      rw [show r - dist x p - (r - dist y p) = dist y p - dist x p by ring, abs_sub_comm]
      exact h
    exact hdist.max_const 0
  let c : NNReal := 2⁻¹
  let F : Plane → Plane := fun x => x + (bump x / 2) • v
  have happ : ApproximatesLinearOn F
      (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) univ c := by
    intro x _ y _
    change ‖(x + (bump x / 2) • v) - (y + (bump y / 2) • v) - (x - y)‖ ≤ _
    rw [show (x + (bump x / 2) • v) - (y + (bump y / 2) • v) - (x - y) =
        (bump x / 2 - bump y / 2) • v by rw [sub_smul]; abel]
    rw [norm_smul, hv, mul_one, ← sub_div, norm_div]
    have h := hlip.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at h
    simp only [NNReal.coe_one, one_mul] at h
    have h' : ‖bump x - bump y‖ ≤ ‖x - y‖ := by
      simpa only [Real.norm_eq_abs] using h
    change _ ≤ (↑(2⁻¹ : NNReal) : ℝ) * ‖x - y‖
    simp only [Real.norm_ofNat, NNReal.coe_inv, NNReal.coe_ofNat, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h' (by norm_num)
  have hc : Subsingleton Plane ∨ c <
      ‖((ContinuousLinearEquiv.refl ℝ Plane).symm : Plane →L[ℝ] Plane)‖₊⁻¹ := by
    right
    change c < ‖ContinuousLinearMap.id ℝ Plane‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id, inv_one]
    norm_num [c]
  let f := happ.toHomeomorph (f' := ContinuousLinearEquiv.refl ℝ Plane) F hc
  have hf (x : Plane) : f x = x + (bump x / 2) • v := rfl
  refine ⟨f, ?_, ?_, ?_⟩
  · intro h
    rw [hf] at h
    have hzero : (bump p / 2) • v = 0 := add_left_cancel (h.trans (add_zero p).symm)
    have hbp : bump p = r := by simp [bump, hr.le]
    have hv' : v ≠ 0 := by intro hz; simp [hz] at hv
    exact (smul_ne_zero (by rw [hbp]; positivity) hv') hzero
  · intro x hx
    have hle : r ≤ dist x p := le_of_not_gt hx
    simp [hf, bump, max_eq_right (sub_nonpos.mpr hle)]
  · intro x
    simp [hf, hq]

private def preserving (U : Subgroup OriginGroup) (q : Plane →ₗ[ℝ] ℝ) :
    Subgroup OriginGroup where
  carrier := {f | f ∈ U ∧ ∀ p : Plane, q (f • p) = q p}
  one_mem' := ⟨U.one_mem, fun p => by rw [one_smul]⟩
  mul_mem' := fun ⟨hf, hp⟩ ⟨hg, hq⟩ =>
    ⟨U.mul_mem hf hg, fun p => by rw [mul_smul, hp, hq]⟩
  inv_mem' := fun {f} ⟨hf, hp⟩ =>
    ⟨U.inv_mem hf, fun p => by simpa only [smul_inv_smul] using (hp (f⁻¹ • p)).symm⟩

-- A point outside the common fixed set can be moved inside a disjoint ball.
private theorem preserving_closure (U : Subgroup OriginGroup) (hU : galoisClosure U = U)
    (q : Plane →ₗ[ℝ] ℝ) (v : Plane) (hv : ‖v‖ = 1) (hq : q v = 0) :
    galoisClosure (preserving U q) = U := by
  let S := MulAction.fixedPoints U Plane
  have hclosed : IsClosed S := by
    change IsClosed (MulAction.fixedPoints U Plane)
    rw [MulAction.fixed_eq_iInter_fixedBy]
    exact isClosed_iInter fun f => isClosed_eq f.1.1.continuous continuous_id
  have horigin : (0 : Plane) ∈ S := by
    intro f
    exact f.1.2
  have hfixed : MulAction.fixedPoints (preserving U q) Plane = S := by
    apply Set.Subset.antisymm _ (fixedPoints_subgroup_antitone OriginGroup Plane
      (show preserving U q ≤ U from fun _ h => h.1))
    intro p hp
    by_contra hnot
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl p hnot
    obtain ⟨f, hmove, hout, hpres⟩ := locallyMove p r hr q v hv hq
    have hfix (x : Plane) (hx : x ∈ S) : f x = x := hout x fun hb => hball hb hx
    let g : OriginGroup := ⟨f, hfix 0 horigin⟩
    have hgU : g ∈ U := by
      rw [← hU]
      exact (mem_fixingSubgroup_iff OriginGroup).mpr hfix
    have hg : g ∈ preserving U q := ⟨hgU, hpres⟩
    exact hmove (hp ⟨g, hg⟩)
  unfold galoisClosure
  rw [hfixed]
  exact hU

end OMA.P_mo_457481

open OMA.S_mo_457481 OMA.P_mo_457481

theorem OMA.solution : type_of% @OMA.S_mo_457481.main := by
  intro U hU
  let fst := LinearMap.fst ℝ ℝ ℝ
  let snd := LinearMap.snd ℝ ℝ ℝ
  have fst_in : preserving U fst ∈ {V : Subgroup OriginGroup | V ≤ U ∧ galoisClosure V = U} :=
    ⟨fun _ h => h.1, preserving_closure U hU fst (0, 1) (by simp [Prod.norm_def]) rfl⟩
  have snd_in : preserving U snd ∈ {V : Subgroup OriginGroup | V ≤ U ∧ galoisClosure V = U} :=
    ⟨fun _ h => h.1, preserving_closure U hU snd (1, 0) (by simp [Prod.norm_def]) rfl⟩
  apply le_antisymm _ bot_le
  intro f hf
  have hfst := (sInf_le fst_in) hf
  have hsnd := (sInf_le snd_in) hf
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply Homeomorph.ext
  intro p
  exact Prod.ext (hfst.2 p) (hsnd.2 p)
