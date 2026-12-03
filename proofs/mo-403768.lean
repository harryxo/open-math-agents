import OMAStatements.S_mo_403768
import Mathlib

open scoped BigOperators ContDiff

namespace OMA.P_mo_403768

open OMA.S_mo_403768

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Each recursive interpolation adds at most one power of the segment parameter. -/
private theorem curve_power_sum {n : ℕ} {b : Set.Icc (0 : ℝ) 1 → Y}
    (hb : b ∈ segmentCurves Y n) :
    ∃ c : ℕ → Y, ∀ t : Set.Icc (0 : ℝ) 1,
      b t = ∑ i ∈ Finset.range (n + 1), (t : ℝ) ^ i • c i := by
  induction n generalizing b with
  | zero =>
    obtain ⟨v, rfl⟩ := hb
    exact ⟨fun _ => v, fun _ => by simp⟩
  | succ n ih =>
    obtain ⟨l, hl, r, hr, rfl⟩ := hb
    obtain ⟨a, ha⟩ := ih hl
    obtain ⟨d, hd⟩ := ih hr
    let shift : ℕ → Y
      | 0 => 0
      | j + 1 => d j - a j
    refine ⟨fun i => (if i ≤ n then a i else 0) + shift i, fun t => ?_⟩
    let u : ℝ := t
    change (1 - u) • l t + u • r t =
      ∑ i ∈ Finset.range (n + 2), u ^ i • ((if i ≤ n then a i else 0) + shift i)
    have hpadded :
        ∑ i ∈ Finset.range (n + 2), u ^ i • (if i ≤ n then a i else 0) = l t := by
      rw [Finset.sum_range_succ, if_neg (Nat.not_succ_le_self n), smul_zero, add_zero, ha]
      exact Finset.sum_congr rfl fun i hi => by
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    have hshift :
        ∑ i ∈ Finset.range (n + 2), u ^ i • shift i = u • (r t - l t) := by
      rw [Finset.sum_range_succ', ha, hd]
      simp only [shift, u, smul_zero, add_zero, pow_succ', mul_smul, smul_sub,
        Finset.smul_sum, Finset.sum_sub_distrib]
    simp only [smul_add, Finset.sum_add_distrib, hpadded, hshift, sub_smul, one_smul,
      smul_sub]
    abel

private theorem derivative_power_sum (c : ℕ → Y) {n i : ℕ}
    (hi : i ∈ Finset.range (n + 1)) :
    iteratedDeriv i (fun t : ℝ => ∑ j ∈ Finset.range (n + 1), t ^ j • c j) 0 =
      (i.factorial : ℝ) • c i := by
  have hsmooth (j : ℕ) : ContDiffAt ℝ (i : ℕ∞ω) (fun t : ℝ => t ^ j) 0 := by
    fun_prop
  rw [iteratedDeriv_fun_sum (fun j _ => (hsmooth j).smul_const (c j))]
  rw [Finset.sum_eq_single i]
  · rw [iteratedDeriv_smul_const (hsmooth i), iteratedDeriv_fun_pow_zero, if_pos rfl]
  · intro j _ hji
    rw [iteratedDeriv_smul_const (hsmooth j), iteratedDeriv_fun_pow_zero,
      if_neg (Ne.symm hji), Nat.cast_zero, zero_smul]
  · exact fun h => (h hi).elim

end OMA.P_mo_403768

open OMA.S_mo_403768 OMA.P_mo_403768

theorem OMA.solution : type_of% @OMA.S_mo_403768.main := by
  intro X Y _ _ _ _ n f hf hseg
  refine ⟨0, fun i => (i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i f 0, ?_⟩
  intro y
  let L : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight y
  have hL (t : ℝ) : L t = t • y := rfl
  let b : Set.Icc (0 : ℝ) 1 → X := fun t => L t.val
  have hb : b ∈ segmentCurves X 1 := by
    refine ⟨fun _ => 0, ⟨0, rfl⟩, fun _ => y, ⟨y, rfl⟩, ?_⟩
    funext t
    simp [b, hL]
  obtain ⟨c, hc⟩ := curve_power_sum (hseg b hb)
  let p : ℝ → Y := fun t => ∑ j ∈ Finset.range (n + 1), t ^ j • c j
  have hEq : Set.EqOn (f ∘ L) p (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact hc ⟨t, ht⟩
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) :=
    uniqueDiffOn_Icc (by norm_num)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  -- Derivatives on the closed interval agree with the ambient derivatives at zero.
  have hder (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      iteratedFDeriv ℝ i f 0 (fun _ => y) = (i.factorial : ℝ) • c i := by
    have hin : (i : ℕ∞ω) ≤ (n : ℕ∞ω) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp : ContDiff ℝ (i : ℕ∞ω) p := by
      dsimp only [p]
      exact ContDiff.sum fun j _ => by fun_prop
    have hg : ContDiff ℝ (i : ℕ∞ω) (f ∘ L) := (hf.of_le hin).comp L.contDiff
    calc
      iteratedFDeriv ℝ i f 0 (fun _ => y) = iteratedDeriv i (f ∘ L) 0 := by
        rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hf 0 hin]
        simp [hL]
      _ = iteratedDeriv i p 0 := by
        rw [← iteratedDerivWithin_eq_iteratedDeriv hu hg.contDiffAt h0,
          ← iteratedDerivWithin_eq_iteratedDeriv hu hp.contDiffAt h0]
        exact iteratedDerivWithin_congr hEq h0
      _ = (i.factorial : ℝ) • c i := derivative_power_sum c hi
  calc
    f y = p 1 := by simpa [hL] using hEq (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
    _ = ∑ i ∈ Finset.range (n + 1), c i := by simp [p]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [sub_zero, smul_apply]
      rw [hder i hi, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
