import OMAStatements.S_mo_351201
import Mathlib

open Filter Topology

namespace OMA.P_mo_351201

open OMA.S_mo_351201

private theorem quadratic_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {C : ℝ} (hC : 0 < C) (hzero : h 0 = 0)
    (hbound : ∀ᶠ x in 𝓝 0, ‖h x‖ ≤ C * ‖x‖ ^ 2) :
    HasFDerivAt h (0 : E →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, hzero, sub_zero, zero_apply]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hbound, Metric.ball_mem_nhds (0 : E) (div_pos hε hC)] with x hx hball
  have hx' : ‖x‖ < ε / C := by
    simpa only [Metric.mem_ball, dist_zero_right] using hball
  calc
    ‖h x‖ ≤ C * ‖x‖ ^ 2 := hx
    _ = (‖x‖ * C) * ‖x‖ := by ring
    _ ≤ ε * ‖x‖ :=
      mul_le_mul_of_nonneg_right ((lt_div_iff₀ hC).mp hx').le (norm_nonneg x)

/- The zeros of u away from the origin give the points of failure. -/
private noncomputable def u (x : ℝ) : ℝ := x ^ 2 * Real.sin x⁻¹

private noncomputable def u' (x : ℝ) : ℝ :=
  if x = 0 then 0 else 2 * x * Real.sin x⁻¹ - Real.cos x⁻¹

private theorem deriv_u (x : ℝ) : HasDerivAt u (u' x) x := by
  by_cases hx : x = 0
  · subst x
    have h : HasFDerivAt u (0 : ℝ →L[ℝ] ℝ) 0 :=
      quadratic_bound zero_lt_one (by simp [u]) (Filter.Eventually.of_forall fun t => by
        rw [u, Real.norm_eq_abs, abs_mul, abs_pow, ← Real.norm_eq_abs, one_mul]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
    simpa [u'] using h.hasDerivAt
  · have h := ((hasDerivAt_id x).pow 2).fun_mul
      ((Real.hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv hx))
    have hval : 2 * x * Real.sin x⁻¹ - Real.cos x⁻¹ =
        2 * x * Real.sin x⁻¹ + x ^ 2 * (Real.cos x⁻¹ * -(x ^ 2)⁻¹) := by
      field_simp [hx] <;> ring
    rw [u', if_neg hx, hval]
    change HasDerivAt (fun t : ℝ => t ^ 2 * Real.sin t⁻¹) _ x
    simpa [Function.comp_def, Pi.pow_apply] using h

private theorem abs_u' (x : ℝ) : |u' x| ≤ 2 * |x| + 1 := by
  by_cases hx : x = 0
  · simp [u', hx]
  · rw [u', if_neg hx, sub_eq_add_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact add_le_add (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
      (Real.abs_cos_le_one _)

/- This homogeneous function has bounded partial derivatives, including at the origin. -/
private noncomputable def g (a b : ℝ) : ℝ := a ^ 2 * b / (a ^ 2 + b ^ 2)

private noncomputable def gx (a b : ℝ) : ℝ :=
  2 * a * b ^ 3 / (a ^ 2 + b ^ 2) ^ 2

private noncomputable def gy (a b : ℝ) : ℝ :=
  a ^ 2 * (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) ^ 2

private theorem deriv_gx (a b : ℝ) : HasDerivAt (fun t => g t b) (gx a b) a := by
  by_cases hb : b = 0
  · subst b
    simpa [g, gx] using hasDerivAt_const a (0 : ℝ)
  · have hd : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    have h := (((hasDerivAt_id a).pow 2).mul_const b).fun_div
      (((hasDerivAt_id a).pow 2).add_const (b ^ 2)) hd
    have hval : gx a b =
        (2 * a * b * (a ^ 2 + b ^ 2) - a ^ 2 * b * (2 * a)) / (a ^ 2 + b ^ 2) ^ 2 := by
      rw [gx]
      apply (div_left_inj' (pow_ne_zero 2 hd)).mpr
      ring
    rw [hval]
    simpa [g, Pi.pow_apply, Pi.div_apply] using h

private theorem deriv_gy (a b : ℝ) : HasDerivAt (fun t => g a t) (gy a b) b := by
  by_cases ha : a = 0
  · subst a
    simpa [g, gy] using hasDerivAt_const b (0 : ℝ)
  · have hd : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    have h := ((hasDerivAt_id b).const_mul (a ^ 2)).fun_div
      (((hasDerivAt_id b).pow 2).const_add (a ^ 2)) hd
    have hval : gy a b =
        (a ^ 2 * (a ^ 2 + b ^ 2) - a ^ 2 * b * (2 * b)) / (a ^ 2 + b ^ 2) ^ 2 := by
      rw [gy]
      apply (div_left_inj' (pow_ne_zero 2 hd)).mpr
      ring
    rw [hval]
    simpa [g, Pi.pow_apply, Pi.div_apply] using h

private theorem abs_g (a b : ℝ) : |g a b| ≤ |b| := by
  have hd : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  rcases hd.eq_or_lt with h | h
  · simp [g, h.symm]
  · rw [g, abs_div, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_pos h, div_le_iff₀ h]
    calc
      a ^ 2 * |b| ≤ (a ^ 2 + b ^ 2) * |b| :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg b)) (abs_nonneg b)
      _ = |b| * (a ^ 2 + b ^ 2) := mul_comm ..

private theorem abs_gx (a b : ℝ) : |gx a b| ≤ 1 := by
  have hd : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  rcases hd.eq_or_lt with h | h
  · simp [gx, h.symm]
  · rw [gx, abs_div, abs_of_pos (pow_pos h _), div_le_iff₀ (pow_pos h _), one_mul]
    have hab : |2 * a * b| ≤ a ^ 2 + b ^ 2 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
    rw [show 2 * a * b ^ 3 = (2 * a * b) * b ^ 2 by ring, abs_mul,
      abs_of_nonneg (sq_nonneg b), pow_two (a ^ 2 + b ^ 2)]
    exact mul_le_mul hab (le_add_of_nonneg_left (sq_nonneg a)) (sq_nonneg b) hd

private theorem abs_gy (a b : ℝ) : |gy a b| ≤ 1 := by
  have hd : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  rcases hd.eq_or_lt with h | h
  · simp [gy, h.symm]
  · rw [gy, abs_div, abs_of_pos (pow_pos h _), div_le_iff₀ (pow_pos h _),
      one_mul, abs_mul, abs_of_nonneg (sq_nonneg a), pow_two (a ^ 2 + b ^ 2)]
    have hab : |a ^ 2 - b ^ 2| ≤ a ^ 2 + b ^ 2 := by
      apply abs_le.mpr
      constructor <;> linarith [sq_nonneg a, sq_nonneg b]
    exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg b)) hab (abs_nonneg _) hd

private noncomputable def f (p : ℝ × ℝ) : ℝ := p.1 ^ 2 * g (u p.1) p.2

private noncomputable def fx (p : ℝ × ℝ) : ℝ :=
  2 * p.1 * g (u p.1) p.2 + p.1 ^ 2 * (gx (u p.1) p.2 * u' p.1)

private noncomputable def fy (p : ℝ × ℝ) : ℝ := p.1 ^ 2 * gy (u p.1) p.2

private theorem line_fx (p : ℝ × ℝ) : HasLineDerivAt ℝ f (fx p) p (1, 0) := by
  have h := ((hasDerivAt_id p.1).pow 2).mul ((deriv_gx (u p.1) p.2).comp p.1 (deriv_u p.1))
  have hshift := h.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add p.1) (by simp)
  simpa [HasLineDerivAt, f, fx, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Function.comp_def,
    Pi.mul_apply, Pi.pow_apply] using hshift

private theorem line_fy (p : ℝ × ℝ) : HasLineDerivAt ℝ f (fy p) p (0, 1) := by
  have h := (deriv_gy (u p.1) p.2).const_mul (p.1 ^ 2)
  have hshift := h.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add p.2) (by simp)
  simpa [HasLineDerivAt, f, fy, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Function.comp_def]
    using hshift

private theorem diff_fx : DifferentiableAt ℝ fx 0 := by
  apply HasFDerivAt.differentiableAt
  apply quadratic_bound (C := 5) (by norm_num) (by simp [fx])
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) zero_lt_one] with p hp
  have hp' : ‖p‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hp
  have hx : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
  have hy : |p.2| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le p
  have hu : |u' p.1| ≤ 3 := (abs_u' _).trans (by linarith)
  calc
    ‖fx p‖ ≤ 2 * |p.1| * |g (u p.1) p.2| +
        |p.1| ^ 2 * (|gx (u p.1) p.2| * |u' p.1|) := by
      rw [fx, Real.norm_eq_abs]
      refine (abs_add_le ..).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
        abs_mul, abs_pow, abs_mul]
    _ ≤ 2 * ‖p‖ * ‖p‖ + ‖p‖ ^ 2 * (1 * 3) := by
      gcongr <;> first | exact (abs_g _ _).trans hy | exact abs_gx _ _
    _ = 5 * ‖p‖ ^ 2 := by ring

private theorem diff_fy : DifferentiableAt ℝ fy 0 := by
  apply HasFDerivAt.differentiableAt
  apply quadratic_bound (C := 1) zero_lt_one (by simp [fy])
  filter_upwards with p
  rw [fy, Real.norm_eq_abs, abs_mul, abs_pow, one_mul]
  have hx : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
  calc
    |p.1| ^ 2 * |gy (u p.1) p.2| ≤ ‖p‖ ^ 2 * 1 := by gcongr; exact abs_gy _ _
    _ = ‖p‖ ^ 2 := mul_one _

private theorem scale_g (t a b : ℝ) (ht : t ≠ 0) :
    g (t * a) (t * b) = t * g a b := by
  unfold g
  rw [show (t * a) ^ 2 * (t * b) = t ^ 2 * (t * (a ^ 2 * b)) by ring,
    show (t * a) ^ 2 + (t * b) ^ 2 = t ^ 2 * (a ^ 2 + b ^ 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 ht), mul_div_assoc]

private theorem not_diff_at_zero_of_u {c : ℝ} (hc : c ≠ 0) (hz : u c = 0)
    (hd : u' c ≠ 0) : ¬ DifferentiableAt ℝ f (c, 0) := by
  rintro ⟨L, hL⟩
  have hx : L (1, 0) = 0 := (hL.hasLineDerivAt (1, 0)).unique (by simpa [fx, gx, g] using line_fx (c, 0))
  have hy : L (0, 1) = 0 := (hL.hasLineDerivAt (0, 1)).unique (by simpa [fy, gy, hz] using line_fy (c, 0))
  let d := u' c
  have hLdiag : L (1, d) = 0 := by
    rw [show ((1 : ℝ), d) = (1, 0) + d • ((0 : ℝ), (1 : ℝ)) by simp [Prod.smul_mk, smul_eq_mul],
      map_add, map_smul, hx, hy, smul_zero, add_zero]
  have hLzero := (hL.hasLineDerivAt (1, d)).tendsto_slope_zero
  rw [hLdiag] at hLzero
  have hu : Tendsto (fun t : ℝ => u (c + t) / t) (𝓝[≠] 0) (𝓝 d) := by
    simpa [hz, div_eq_mul_inv, smul_eq_mul, mul_comm] using (deriv_u c).tendsto_slope_zero
  have htg : Tendsto (fun t : ℝ => g (u (c + t) / t) d) (𝓝[≠] 0) (𝓝 (g d d)) := by
    have hn := (hu.pow 2).mul_const d
    have hden := (hu.pow 2).add_const (d ^ 2)
    exact hn.div hden (by change d ^ 2 + d ^ 2 ≠ 0; positivity)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hct : Tendsto (fun t : ℝ => (c + t) ^ 2) (𝓝[≠] 0) (𝓝 (c ^ 2)) := by
    simpa only [add_zero] using (ht.const_add c).pow 2
  have heq : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      (c + t) ^ 2 * g (u (c + t) / t) d =
      t⁻¹ • (f ((c, 0) + t • (1, d)) - f (c, 0)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [f, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, zero_add,
      g, mul_zero, zero_div, sub_zero]
    change (c + t) ^ 2 * g (u (c + t) / t) d =
      t⁻¹ * ((c + t) ^ 2 * g (u (c + t)) (t * d))
    have hscale := scale_g t (u (c + t) / t) d ht
    rw [show t * (u (c + t) / t) = u (c + t) by field_simp] at hscale
    rw [hscale]
    field_simp
  have hlim := (hct.mul htg).congr' heq
  have h0 : c ^ 2 * g d d = 0 := tendsto_nhds_unique hlim hLzero
  have hgd : g d d = d / 2 := by
    unfold g
    have hd' : d ≠ 0 := hd
    field_simp
    <;> ring
  exact (mul_ne_zero (pow_ne_zero 2 hc) (by rw [hgd]; exact div_ne_zero hd (by norm_num))) h0

private noncomputable def center (n : ℕ) : ℝ := (((n + 1 : ℕ) : ℝ) * Real.pi)⁻¹

private theorem center_pos (n : ℕ) : 0 < center n := by
  unfold center
  positivity

private theorem center_limit : Tendsto center atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  change Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) * Real.pi)⁻¹) atTop (𝓝 0)
  simpa [mul_inv, one_div, mul_comm] using h.mul_const Real.pi⁻¹

private theorem center_not_diff (n : ℕ) : ¬ DifferentiableAt ℝ f (center n, 0) := by
  have hp := (center_pos n).ne'
  have hsin : Real.sin (center n)⁻¹ = 0 := by
    rw [center, inv_inv]
    exact Real.sin_nat_mul_pi (n + 1)
  have hcos : Real.cos (center n)⁻¹ ≠ 0 := by
    rw [center, inv_inv, Real.cos_nat_mul_pi]
    exact pow_ne_zero _ (by norm_num)
  apply not_diff_at_zero_of_u hp
  · simp [u, hsin]
  · simp [u', hp, hsin, hcos]

theorem example_spec : TwiceDiffDef1 f 0 ∧ ¬ TwiceDiffDef2 f 0 := by
  constructor
  · intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · refine ⟨Filter.Eventually.of_forall fun p => (line_fx p).lineDifferentiableAt, ?_⟩
      simp_rw [(line_fx _).lineDeriv]
      exact diff_fx
    · refine ⟨Filter.Eventually.of_forall fun p => (line_fy p).lineDifferentiableAt, ?_⟩
      simp_rw [(line_fy _).lineDeriv]
      exact diff_fy
  · intro h
    have ht : Tendsto (fun n : ℕ => (center n, (0 : ℝ))) atTop (𝓝 (0 : ℝ × ℝ)) :=
      center_limit.prodMk_nhds tendsto_const_nhds
    have hev := ht.eventually h.1
    obtain ⟨n, hn⟩ := hev.exists
    exact center_not_diff n hn

end OMA.P_mo_351201

theorem OMA.solution : type_of% @OMA.S_mo_351201.main := by
  exact ⟨_, OMA.P_mo_351201.example_spec⟩
