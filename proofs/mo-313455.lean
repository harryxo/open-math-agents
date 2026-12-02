import OMAStatements.S_mo_313455
import Mathlib

open Filter
open scoped Topology

namespace OMA.P_mo_313455

private theorem concave_gap_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ}
    (hg : ConcaveOn ℝ Set.univ g) {x : E} (hx : DifferentiableAt ℝ g x) (z : E) :
    g z - g x ≤ ‖gradient g x‖ * ‖z - x‖ := by
  let line : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x z
  have hconc : ConcaveOn ℝ Set.univ (g ∘ line) := by
    simpa using hg.comp_affineMap line
  have hd : HasDerivAt (g ∘ line) (inner ℝ (gradient g x) (z - x)) 0 := by
    have hx' : HasGradientAt g (gradient g x) (line 0) := by
      simpa [line] using hx.hasGradientAt
    have hl : HasDerivAt line (z - x) 0 := AffineMap.hasDerivAt_lineMap
    simpa only [InnerProductSpace.toDual_apply_apply] using hx'.hasFDerivAt.comp_hasDerivAt 0 hl
  have hs := hconc.slope_le_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one hd
  have hi : g z - g x ≤ inner ℝ (gradient g x) (z - x) := by
    simpa [slope, Function.comp_def, line, vsub_eq_sub] using hs
  exact hi.trans (real_inner_le_norm _ _)

private theorem gap_tendsto {gap size error : ℕ → ℝ} {r B : ℝ}
    (hr : 0 < r) (hB : 0 < B) (hgap : ∀ n, 0 ≤ gap n)
    (hbound : ∀ n, gap n ≤ B * size n)
    (hrec : ∀ n, gap (n + 1) ≤ gap n - r * size n ^ 2 - error n)
    (herr : Tendsto error atTop (𝓝 0)) :
    Tendsto gap atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  let a := (ε / 2) / B
  let c := r * a ^ 2 / 2
  have ha : 0 < a := by positivity
  have hc : 0 < c := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 herr (min (ε / 2) c)
    (lt_min (by positivity) hc)
  have herror (n : ℕ) (hn : N ≤ n) : |error n| < min (ε / 2) c := by
    simpa [Real.dist_eq] using hN n hn
  have hdrop (n : ℕ) (hn : N ≤ n) (hlarge : ε / 2 ≤ gap n) :
      gap (n + 1) ≤ gap n - c := by
    have hale : a ≤ size n := (div_le_iff₀ hB).2 (by linarith [hbound n])
    have hsq : r * a ^ 2 ≤ r * size n ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hale 2) hr.le
    have he : |error n| < c := (herror n hn).trans_le (min_le_right _ _)
    dsimp [c] at he ⊢
    linarith [hrec n, neg_abs_le (error n)]
  have hstay (n : ℕ) (hn : N ≤ n) (hsmall : gap n < ε) :
      gap (n + 1) < ε := by
    by_cases hlarge : ε / 2 ≤ gap n
    · linarith [hdrop n hn hlarge]
    · have he : |error n| < ε / 2 := (herror n hn).trans_le (min_le_left _ _)
      have hpenalty : 0 ≤ r * size n ^ 2 := by positivity
      linarith [hrec n, neg_abs_le (error n)]
  -- Above the threshold the gap drops by at least c at every step.
  have hhit : ∃ n, N ≤ n ∧ gap n < ε := by
    by_contra! h
    have hlinear (k : ℕ) : gap (N + k) ≤ gap N - (k : ℝ) * c := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hn : N ≤ N + k := by omega
        have hd := hdrop (N + k) hn (by linarith [h (N + k) hn])
        rw [Nat.add_succ, Nat.cast_succ]
        change gap (N + k + 1) ≤ gap N - ((k : ℝ) + 1) * c
        linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (gap N / c)
    have hk' := (div_lt_iff₀ hc).1 hk
    linarith [hlinear k, hgap (N + k)]
  obtain ⟨K, hNK, hK⟩ := hhit
  refine ⟨K, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hgap n)]
  exact Nat.le_induction hK (fun i hi hsmall => hstay i (hNK.trans hi) hsmall) n hn

end OMA.P_mo_313455

open OMA.P_mo_313455 OMA.S_mo_313455

theorem OMA.solution : type_of% @OMA.S_mo_313455.main := by
  intro m r g y hr hdiff hconc hmax hbounded hascent herr
  obtain ⟨z, hz⟩ := hmax
  obtain ⟨R, hR⟩ := hbounded.exists_norm_le
  let B := ‖z‖ + R + 1
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hR _ ⟨0, rfl⟩)
  have hB : 0 < B := by dsimp [B]; positivity
  let gap (k : ℕ) := g z - g (y k)
  let size (k : ℕ) := ‖gradient g (y k)‖
  let error (k : ℕ) := g (y (k + 1)) - g (step r g (y k))
  have hgap (k : ℕ) : 0 ≤ gap k := sub_nonneg.mpr (hz _)
  have hsize (k : ℕ) : 0 ≤ size k := norm_nonneg _
  have hbound (k : ℕ) : gap k ≤ B * size k := by
    have hdist : ‖z - y k‖ ≤ B := by
      dsimp [B]
      linarith [norm_sub_le z (y k), hR (y k) ⟨k, rfl⟩]
    calc
      gap k ≤ size k * ‖z - y k‖ :=
        concave_gap_le hconc (hdiff.differentiable (by norm_num) (y k)) z
      _ ≤ size k * B := mul_le_mul_of_nonneg_left hdist (hsize k)
      _ = B * size k := mul_comm _ _
  have hrec (k : ℕ) : gap (k + 1) ≤ gap k - r * size k ^ 2 - error k := by
    dsimp [gap, size, error]
    linarith [hascent k]
  have hg := gap_tendsto hr hB hgap hbound hrec herr
  change Tendsto size atTop (𝓝 0)
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  have hδ : 0 < r * ε ^ 2 / 2 := by positivity
  obtain ⟨Ng, hNg⟩ := Metric.tendsto_atTop.1 hg _ hδ
  have herr' : Tendsto error atTop (𝓝 0) := herr
  obtain ⟨Ne, hNe⟩ := Metric.tendsto_atTop.1 herr' _ hδ
  refine ⟨max Ng Ne, fun k hk => ?_⟩
  have hgk : gap k < r * ε ^ 2 / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (hgap k)] using hNg k ((le_max_left Ng Ne).trans hk)
  have hek : |error k| < r * ε ^ 2 / 2 := by
    simpa [Real.dist_eq] using hNe k ((le_max_right Ng Ne).trans hk)
  have hs : r * size k ^ 2 < r * ε ^ 2 := by
    linarith [hrec k, hgap (k + 1), neg_abs_le (error k)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsize k)]
  by_contra! h
  exact (not_le_of_gt hs) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h 2) hr.le)
