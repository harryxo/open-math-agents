import OMAStatements.S_mo_254585
import Mathlib

open Set Filter Topology MeasureTheory
open scoped unitInterval

namespace OMA.P_mo_254585

open OMA.S_mo_254585

private noncomputable def zeroData : H1Data := by
  refine ⟨(0, 0), ?_⟩
  intro φ _ _ _
  have hzero (h : I → ℝ) : (∫ t : I, (0 : L2) t * h t) = 0 := by
    calc
      _ = ∫ _ : I, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure I)] with t ht
        change (0 : L2) t = 0 at ht
        simp
      _ = 0 := by simp
  change (∫ t : I, (0 : L2) t * deriv φ t) = -(∫ t : I, (0 : L2) t * φ t)
  rw [hzero, hzero, neg_zero]

private theorem residual_nonempty (l : ℝ) (f : L2) :
    (range (residual l f)).Nonempty := ⟨_, mem_range_self zeroData⟩

private theorem residual_bddBelow (l : ℝ) (f : L2) :
    BddBelow (range (residual l f)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact Real.sqrt_nonneg _

private noncomputable def ratio (l m : ℝ) :=
  max (Real.sqrt l / Real.sqrt m) (Real.sqrt m / Real.sqrt l)

private noncomputable def shift (l : ℝ) (f g : L2) :=
  Real.sqrt l * ‖f - g‖

private theorem ratio_pos {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    0 < ratio l m :=
  (div_pos (Real.sqrt_pos.2 hl) (Real.sqrt_pos.2 hm)).trans_le (le_max_left _ _)

private theorem sqrt_pair_le {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hac : a ≤ c + e) (hbd : b ≤ d) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (c ^ 2 + d ^ 2) + e := by
  let z := Real.sqrt (c ^ 2 + d ^ 2)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hzsq : z ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  have hcz : c ≤ z := (sq_le_sq₀ hc hz).mp (by rw [hzsq]; exact le_add_of_nonneg_right (sq_nonneg d))
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg hz he)).mp
  rw [Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)]
  change a ^ 2 + b ^ 2 ≤ (z + e) ^ 2
  have h₁ := (sq_le_sq₀ ha (add_nonneg hc he)).2 hac
  have h₂ := (sq_le_sq₀ hb hd).2 hbd
  have h₃ := mul_le_mul_of_nonneg_right hcz he
  nlinarith only [h₁, h₂, h₃, hzsq]

private theorem residual_le {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (f g : L2) (v : H1Data) :
    residual l f v ≤ ratio l m * residual m g v + shift l f g := by
  let L := Real.sqrt l
  let M := Real.sqrt m
  let R := ratio l m
  have hL : 0 < L := Real.sqrt_pos.2 hl
  have hM : 0 < M := Real.sqrt_pos.2 hm
  have hR : 0 < R := ratio_pos hl hm
  have hFit : L ≤ R * M := (div_le_iff₀ hM).mp (le_max_left _ _)
  have hDeriv : L⁻¹ ≤ R * M⁻¹ := by
    calc
      L⁻¹ = (M / L) * M⁻¹ := by field_simp [hL.ne', hM.ne']
      _ ≤ R * M⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  let a := L * ‖v.1.1 - f‖
  let b := L⁻¹ * ‖v.1.2‖
  let c := R * (M * ‖v.1.1 - g‖)
  let d := R * (M⁻¹ * ‖v.1.2‖)
  let e := shift l f g
  have hnorm : ‖v.1.1 - f‖ ≤ ‖v.1.1 - g‖ + ‖f - g‖ := by
    simpa only [dist_eq_norm, norm_sub_rev g f] using dist_triangle v.1.1 g f
  have hac : a ≤ c + e := by
    calc
      a ≤ L * (‖v.1.1 - g‖ + ‖f - g‖) := mul_le_mul_of_nonneg_left hnorm hL.le
      _ = L * ‖v.1.1 - g‖ + e := by simp only [e, shift, L, mul_add]
      _ ≤ c + e := by
        have hc : L * ‖v.1.1 - g‖ ≤ c := by
          change L * ‖v.1.1 - g‖ ≤ R * (M * ‖v.1.1 - g‖)
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hFit (norm_nonneg _)
        exact add_le_add hc le_rfl
  have hbd : b ≤ d := by
    change L⁻¹ * ‖v.1.2‖ ≤ R * (M⁻¹ * ‖v.1.2‖)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hDeriv (norm_nonneg _)
  have hs : Real.sqrt (c ^ 2 + d ^ 2) = R * residual m g v := by
    rw [show c ^ 2 + d ^ 2 =
        R ^ 2 * ((M * ‖v.1.1 - g‖) ^ 2 + (M⁻¹ * ‖v.1.2‖) ^ 2) by dsimp [c, d]; ring,
      Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
    rfl
  change Real.sqrt (a ^ 2 + b ^ 2) ≤ R * residual m g v + e
  rw [← hs]
  apply sqrt_pair_le _ _ _ _ _ hac hbd
  all_goals dsimp [a, b, c, d, e, shift]; positivity

-- The same comparison holds after taking an infimum over all Sobolev data.
private theorem side_le {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (f g : L2) :
    side l f ≤ ratio l m * side m g + shift l f g := by
  have hr := ratio_pos hl hm
  have h : (side l f - shift l f g) / ratio l m ≤ side m g := by
    apply le_csInf (residual_nonempty m g)
    rintro _ ⟨v, rfl⟩
    apply (div_le_iff₀ hr).mpr
    have hv : side l f ≤ residual l f v := csInf_le (residual_bddBelow l f) (mem_range_self v)
    linarith only [hv, residual_le hl hm f g v]
  have hv := (div_le_iff₀ hr).mp h
  linarith only [hv]

private theorem continuous_side {T : Type*} [TopologicalSpace T] {length : T → ℝ} {data : T → L2}
    (hL : Continuous length) (hpos : ∀ x, 0 < length x) (hdata : Continuous data) :
    Continuous (fun x => side (length x) (data x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let k := side (length x) (data x)
  let low (y : T) := (k - shift (length x) (data x) (data y)) / ratio (length x) (length y)
  let high (y : T) := ratio (length y) (length x) * k + shift (length y) (data y) (data x)
  have hs : Continuous (fun y => Real.sqrt (length y)) := Real.continuous_sqrt.comp hL
  have hr1 : Continuous (fun y => ratio (length x) (length y)) := by
    unfold ratio
    exact (continuous_const.div hs (fun y => (Real.sqrt_pos.2 (hpos y)).ne')).max
      (hs.div_const _)
  have hr2 : Continuous (fun y => ratio (length y) (length x)) := by
    unfold ratio
    exact (hs.div_const _).max (continuous_const.div hs (fun y => (Real.sqrt_pos.2 (hpos y)).ne'))
  have hl : Continuous low := by
    refine (continuous_const.sub (continuous_const.mul (continuous_const.sub hdata).norm)).div
      hr1 (fun y => (ratio_pos (hpos x) (hpos y)).ne')
  have hh : Continuous high := by
    exact (hr2.mul continuous_const).add (hs.mul (hdata.sub continuous_const).norm)
  have hself : ratio (length x) (length x) = 1 := by
    simp [ratio, (Real.sqrt_pos.2 (hpos x)).ne']
  have hlo : low x = k := by simp [low, hself, shift]
  have hhi : high x = k := by simp [high, hself, shift]
  change Tendsto (fun y => side (length y) (data y)) (𝓝 x) (𝓝 k)
  have hloLim : Tendsto low (𝓝 x) (𝓝 k) := by
    rw [← hlo]
    exact hl.continuousAt
  have hhiLim : Tendsto high (𝓝 x) (𝓝 k) := by
    rw [← hhi]
    exact hh.continuousAt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hloLim hhiLim
  · intro y
    apply (div_le_iff₀ (ratio_pos (hpos x) (hpos y))).mpr
    have h := side_le (hpos x) (hpos y) (data x) (data y)
    change side (length x) (data x) - shift (length x) (data x) (data y) ≤
      side (length y) (data y) * _
    linarith only [h]
  · intro y
    exact side_le (hpos y) (hpos x) (data y) (data x)

private theorem continuous_unitPoint : Continuous unitPoint :=
  continuous_subtype_val.subtype_mk _

private theorem continuous_affineDatum (f : C(I, ℝ)) {a b : Split → I}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => ContinuousMap.toLp 2 (volume : Measure I) ℝ
      (f.comp ⟨Set.Icc.convexComb (a x) (b x), Set.Icc.continuous_convexComb _ _⟩)) := by
  apply (ContinuousMap.toLp 2 (volume : Measure I) ℝ).continuous.comp
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (Set.Icc.continuous_convexComb_prod.comp
    ((ha.comp continuous_fst).prodMk ((hb.comp continuous_fst).prodMk continuous_snd)))

theorem continuity (f : C(I, ℝ)) : Continuous (minimumEnergy f) := by
  have hleft : Continuous (leftDatum f) := continuous_affineDatum f continuous_const continuous_unitPoint
  have hright : Continuous (rightDatum f) := continuous_affineDatum f continuous_unitPoint continuous_const
  have hL := continuous_side (length := fun x : Split => (x : ℝ)) continuous_subtype_val
    (fun x => x.2.1) hleft
  have hR := continuous_side (length := fun x : Split => 1 - (x : ℝ))
    (continuous_const.sub continuous_subtype_val) (fun x => sub_pos.mpr x.2.2) hright
  exact (hL.pow 2).add (hR.pow 2)

end OMA.P_mo_254585

theorem OMA.solution : type_of% @OMA.S_mo_254585.main := by
  intro f _
  exact OMA.P_mo_254585.continuity f
