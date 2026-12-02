import OMAStatements.S_mo_314696
import Mathlib

namespace OMA.P_mo_314696

open Set Filter BoundedContinuousFunction OMA.S_mo_314696
open scoped NNReal Topology

private theorem lipschitzOn_rectangle {a b T α β C : ℝ} {f : ℝ × ℝ → ℝ}
    (hC : 0 ≤ C) (hf : OMA.S_mo_314696.upperBound a b T α β C f) :
    LipschitzOnWith (⟨2 * C, by positivity⟩ : ℝ≥0) f
      (OMA.S_mo_314696.rectangle a b T) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  have hx : |f (p.1, p.2) - f (q.1, p.2)| ≤ C * |p.1 - q.1| := by
    simpa only [Real.norm_eq_abs] using
      (Convex.norm_image_sub_le_of_norm_deriv_le
        (f := fun x => f (x, p.2)) (s := Ioo a b)
        (fun x hx => (hf.1 (x, p.2) ⟨hx, hp.2⟩).1)
        (fun x hx => by
          rw [Real.norm_eq_abs]
          exact hf.2.2.1.1 (x, p.2) ⟨hx, hp.2⟩)
        (convex_Ioo a b) hq.1 hp.1)
  have ht : |f (q.1, p.2) - f (q.1, q.2)| ≤ C * |p.2 - q.2| := by
    simpa only [Real.norm_eq_abs] using
      (Convex.norm_image_sub_le_of_norm_deriv_le
        (f := fun t => f (q.1, t)) (s := Ioo 0 T)
        (fun t ht => (hf.1 (q.1, t) ⟨hq.1, ht⟩).2.2)
        (fun t ht => by
          rw [Real.norm_eq_abs]
          exact hf.2.2.2.2.1 (q.1, t) ⟨hq.1, ht⟩)
        (convex_Ioo 0 T) hq.2 hp.2)
  simp only [Prod.dist_eq, Real.dist_eq]
  change |f p - f q| ≤ 2 * C * max |p.1 - q.1| |p.2 - q.2|
  calc
    |f p - f q| ≤ |f (p.1, p.2) - f (q.1, p.2)| +
        |f (q.1, p.2) - f (q.1, q.2)| := by
      simpa only [Real.dist_eq] using dist_triangle (f p) (f (q.1, p.2)) (f q)
    _ ≤ C * |p.1 - q.1| + C * |p.2 - q.2| := add_le_add hx ht
    _ ≤ 2 * C * max |p.1 - q.1| |p.2 - q.2| := by
      rw [show 2 * C * max |p.1 - q.1| |p.2 - q.2| =
        C * max |p.1 - q.1| |p.2 - q.2| + C * max |p.1 - q.1| |p.2 - q.2| by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hC)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hC)

set_option maxHeartbeats 600000 in
private theorem uniform_subsequence {D : Type} [MetricSpace D] [CompactSpace D]
    {L : ℝ≥0} {C : ℝ} (F : ℕ → D →ᵇ ℝ)
    (hF : ∀ n, LipschitzWith L (F n)) (hbound : ∀ n x, |F n x| ≤ C) :
    ∃ (f : D →ᵇ ℝ) (φ : ℕ → ℕ), LipschitzWith L f ∧ StrictMono φ ∧
      Tendsto (F ∘ φ) atTop (𝓝 f) := by
  let A : Set (D →ᵇ ℝ) := {f | LipschitzWith L f ∧ ∀ x, |f x| ≤ C}
  have hclosedL : IsClosed {f : D →ᵇ ℝ | LipschitzWith L f} := by
    simp only [lipschitzWith_iff_dist_le_mul, ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_eval_const x : Continuous fun f : D →ᵇ ℝ => f x).dist
        (continuous_eval_const y)) continuous_const
  have hclosedB : IsClosed {f : D →ᵇ ℝ | ∀ x, |f x| ≤ C} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_le ((continuous_eval_const x : Continuous fun f : D →ᵇ ℝ => f x).abs)
        continuous_const
  have hcompact : IsCompact A := by
    refine arzela_ascoli₂ (Icc (-C) C) isCompact_Icc A (hclosedL.inter hclosedB) ?_ ?_
    · intro f x hf
      exact abs_le.mp (hf.2 x)
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε / ((L : ℝ) + 1), by positivity, ?_⟩
      intro y hy f
      have hb := f.property.1.dist_le_mul x y
      rw [dist_comm y x] at hy
      have hy' := (lt_div_iff₀ (by positivity : 0 < (L : ℝ) + 1)).mp hy
      exact hb.trans_lt (by nlinarith [dist_nonneg (x := x) (y := y)])
  obtain ⟨f, hf, φ, hφ, hlim⟩ := hcompact.isSeqCompact (x := F) (fun n => ⟨hF n, hbound n⟩)
  exact ⟨f, φ, hf.1, hφ, hlim⟩

private theorem holder_interpolation {θ ε K : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ δ > 0, ∀ d v : ℝ, 0 ≤ d → v ≤ K * d → v ≤ 2 * δ → v ≤ ε * d ^ θ := by
  let η := (ε / (K + 1)) ^ (1 / (1 - θ))
  have hbase : 0 < ε / (K + 1) := by positivity
  have hη : 0 < η := Real.rpow_pos_of_pos hbase _
  have hηpow : η ^ (1 - θ) = ε / (K + 1) := by
    dsimp [η]
    rw [← Real.rpow_mul hbase.le]
    rw [show 1 / (1 - θ) * (1 - θ) = 1 by
      exact div_mul_cancel₀ 1 (sub_ne_zero.mpr hθ'.ne')]
    exact Real.rpow_one _
  have hKη : K * η ^ (1 - θ) ≤ ε := by
    rw [hηpow, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < K + 1)]
    linarith
  refine ⟨ε * η ^ θ / 2, by positivity, ?_⟩
  intro d v hd hLip hsup
  by_cases h : d ≤ η
  · have hsplit : d ^ (1 - θ) * d ^ θ = d := by
      rw [← Real.rpow_add_of_nonneg hd (by linarith) hθ.le,
        show 1 - θ + θ = 1 by ring, Real.rpow_one]
    have hpow := Real.rpow_le_rpow hd h (sub_nonneg.mpr hθ'.le)
    calc
      v ≤ K * d := hLip
      _ = (K * d ^ (1 - θ)) * d ^ θ := by rw [mul_assoc, hsplit]
      _ ≤ ε * d ^ θ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hpow hK).trans hKη) (Real.rpow_nonneg hd _)
  · calc
      v ≤ 2 * (ε * η ^ θ / 2) := hsup
      _ = ε * η ^ θ := by ring
      _ ≤ ε * d ^ θ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hη.le (le_of_not_ge h) hθ.le) hε.le

private theorem compact_embedding :
    ∀ (a b T σ : ℝ), a < b → 0 < T → 0 < σ → σ < 1 →
    ∀ (u : ℕ → ℝ × ℝ → ℝ) (C : ℝ), 0 ≤ C →
    (∀ n, OMA.S_mo_314696.upperBound a b T σ (σ / 2) C (u n)) →
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → ℝ), StrictMono φ ∧
      (∃ D : ℝ, 0 ≤ D ∧ OMA.S_mo_314696.holderBound a b T σ (σ / 2) D v) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        OMA.S_mo_314696.holderBound a b T σ (σ / 2) ε (fun p => u (φ n) p - v p) := by
  classical
  intro a b T σ hab hT hσ hσ' u C hC hu
  let Q := rectangle a b T
  let K := Icc a b ×ˢ Icc 0 T
  let L : ℝ≥0 := ⟨2 * C, by positivity⟩
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hclosure : closure Q = K := by
    simp only [Q, rectangle, closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hT.ne, K]
  have hsub : Q ⊆ K := by
    rw [← hclosure]
    exact subset_closure
  have hext : ∀ n, ∃ g : ℝ × ℝ → ℝ, LipschitzWith L g ∧ EqOn (u n) g Q :=
    fun n => (lipschitzOn_rectangle hC (hu n)).extend_real
  choose g hg using hext
  let F (n : ℕ) : K →ᵇ ℝ :=
    mkOfCompact ⟨fun p => g n p, (hg n).1.continuous.comp continuous_subtype_val⟩
  have hFL (n : ℕ) : LipschitzWith L (F n) :=
    (hg n).1.comp (LipschitzWith.subtype_val K) |>.weaken (by simp)
  have hFB (n : ℕ) (p : K) : |F n p| ≤ C := by
    change |g n p| ≤ C
    have hle : closure Q ⊆ {x | |g n x| ≤ C} := by
      refine closure_minimal (fun x hx => ?_) (isClosed_le (hg n).1.continuous.abs continuous_const)
      change |g n x| ≤ C
      rw [← (hg n).2 hx]
      exact (hu n).2.1.1 x hx
    exact hle (hclosure.symm ▸ p.property)
  obtain ⟨f, φ, hfL, hφ, hlim⟩ := uniform_subsequence F hFL hFB
  let v (p : ℝ × ℝ) : ℝ := if h : p ∈ K then f ⟨p, h⟩ else 0
  let w (n : ℕ) (p : ℝ × ℝ) : ℝ := u (φ n) p - v p
  have hvalue (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ Q) :
      w n p = F (φ n) ⟨p, hsub hp⟩ - f ⟨p, hsub hp⟩ := by
    simp only [w, v, dif_pos (hsub hp), F, mkOfCompact_apply, ContinuousMap.coe_mk,
      (hg (φ n)).2 hp]
  have hsup (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ Q) :
      |w n p| ≤ dist (F (φ n)) f := by
    rw [hvalue n hp, ← Real.dist_eq]
    exact dist_coe_le_dist (⟨p, hsub hp⟩ : K)
  have hosc (n : ℕ) {p q : ℝ × ℝ} (hp : p ∈ Q) (hq : q ∈ Q) :
      |w n p - w n q| ≤ 2 * dist (F (φ n)) f := by
    calc
      |w n p - w n q| ≤ |w n p| + |w n q| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (w n p) (w n q)
      _ ≤ 2 * dist (F (φ n)) f := by linarith [hsup n hp, hsup n hq]
  have hLip (n : ℕ) {p q : ℝ × ℝ} (hp : p ∈ Q) (hq : q ∈ Q) :
      |w n p - w n q| ≤ 4 * C * dist p q := by
    let P : K := ⟨p, hsub hp⟩
    let Q' : K := ⟨q, hsub hq⟩
    have h₁ := (hFL (φ n)).dist_le_mul P Q'
    have h₂ := hfL.dist_le_mul P Q'
    change dist (F (φ n) P) (F (φ n) Q') ≤ 2 * C * dist p q at h₁
    change dist (f P) (f Q') ≤ 2 * C * dist p q at h₂
    rw [Real.dist_eq] at h₁ h₂
    rw [hvalue n hp, hvalue n hq]
    change |(F (φ n) P - f P) - (F (φ n) Q' - f Q')| ≤ _
    calc
      _ = |(F (φ n) P - F (φ n) Q') - (f P - f Q')| := by congr 1 <;> ring
      _ ≤ |F (φ n) P - F (φ n) Q'| + |f P - f Q'| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (F (φ n) P - F (φ n) Q') (f P - f Q')
      _ ≤ 4 * C * dist p q := by linarith
  have hconv : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, holderBound a b T σ (σ / 2) ε (w n) := by
    intro ε hε
    obtain ⟨δx, hδx, hx⟩ := holder_interpolation hσ hσ' hε (show 0 ≤ 4 * C by positivity)
    obtain ⟨δt, hδt, ht⟩ := holder_interpolation (show 0 < σ / 2 by positivity)
      (show σ / 2 < 1 by linarith) hε (show 0 ≤ 4 * C by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim
      (min ε (min δx δt)) (lt_min hε (lt_min hδx hδt))
    refine ⟨N, fun n hn => ⟨?_, ?_, ?_⟩⟩
    · intro p hp
      exact (hsup n hp).trans ((hN n hn).le.trans (min_le_left _ _))
    · intro x hxmem y hymem t htmem
      have hp : (x, t) ∈ Q := ⟨hxmem, htmem⟩
      have hq : (y, t) ∈ Q := ⟨hymem, htmem⟩
      refine hx _ _ (abs_nonneg _) ?_ ?_
      · simpa only [Prod.dist_eq, Prod.fst, Prod.snd, dist_self,
          Real.dist_eq, max_eq_left (abs_nonneg (x - y))] using hLip n hp hq
      · have hδ : dist (F (φ n)) f ≤ δx :=
          (hN n hn).le.trans ((min_le_right _ _).trans (min_le_left _ _))
        exact (hosc n hp hq).trans (by linarith)
    · intro x hxmem t htmem s hsmem
      have hp : (x, t) ∈ Q := ⟨hxmem, htmem⟩
      have hq : (x, s) ∈ Q := ⟨hxmem, hsmem⟩
      refine ht _ _ (abs_nonneg _) ?_ ?_
      · simpa only [Prod.dist_eq, Prod.fst, Prod.snd, dist_self,
          Real.dist_eq, max_eq_right (abs_nonneg (t - s))] using hLip n hp hq
      · have hδ : dist (F (φ n)) f ≤ δt :=
          (hN n hn).le.trans ((min_le_right _ _).trans (min_le_right _ _))
        exact (hosc n hp hq).trans (by linarith)
  refine ⟨φ, v, hφ, ?_, hconv⟩
  obtain ⟨N, hN⟩ := hconv 1 zero_lt_one
  have hw := hN N le_rfl
  have hu' := (hu (φ N)).2.1
  refine ⟨C + 1, by positivity, ?_, ?_, ?_⟩
  · intro p hp
    calc
      |v p| = |u (φ N) p - w N p| := by congr 1 <;> dsimp [w] <;> ring
      _ ≤ |u (φ N) p| + |w N p| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (u (φ N) p) (w N p)
      _ ≤ C + 1 := add_le_add (hu'.1 p hp) (hw.1 p hp)
  · intro x hx y hy t ht
    calc
      _ = |(u (φ N) (x, t) - u (φ N) (y, t)) - (w N (x, t) - w N (y, t))| := by
        congr 1 <;> dsimp [w] <;> ring
      _ ≤ |u (φ N) (x, t) - u (φ N) (y, t)| + |w N (x, t) - w N (y, t)| := by
        simpa only [Real.norm_eq_abs] using
          norm_sub_le (u (φ N) (x, t) - u (φ N) (y, t)) (w N (x, t) - w N (y, t))
      _ ≤ (C + 1) * |x - y| ^ σ := by
        rw [add_mul]
        exact add_le_add (hu'.2.1 x hx y hy t ht) (hw.2.1 x hx y hy t ht)
  · intro x hx t ht s hs
    calc
      _ = |(u (φ N) (x, t) - u (φ N) (x, s)) - (w N (x, t) - w N (x, s))| := by
        congr 1 <;> dsimp [w] <;> ring
      _ ≤ |u (φ N) (x, t) - u (φ N) (x, s)| + |w N (x, t) - w N (x, s)| := by
        simpa only [Real.norm_eq_abs] using
          norm_sub_le (u (φ N) (x, t) - u (φ N) (x, s)) (w N (x, t) - w N (x, s))
      _ ≤ (C + 1) * |t - s| ^ (σ / 2) := by
        rw [add_mul]
        exact add_le_add (hu'.2.2 x hx t ht s hs) (hw.2.2 x hx t ht s hs)

end OMA.P_mo_314696

theorem OMA.solution : type_of% @OMA.S_mo_314696.main := by
  exact OMA.P_mo_314696.compact_embedding
