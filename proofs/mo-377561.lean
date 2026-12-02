import OMAStatements.S_mo_377561
import Mathlib

namespace OMA.P_mo_377561

open MeasureTheory Finset

private def initial (n k : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < k

private theorem initial_zero (n : ℕ) : initial n 0 = ∅ := by simp [initial]

private theorem initial_full (n : ℕ) : initial n n = univ := by
  exact filter_true_of_mem fun i _ => i.isLt

private theorem initial_excludes {n : ℕ} (i : Fin n) : i ∉ initial n i.val := by
  simp [initial]

private theorem initial_step {n : ℕ} (i : Fin n) :
    initial n (i.val + 1) = insert i (initial n i.val) := by
  classical
  ext j
  simp [initial, Fin.ext_iff]
  omega

private theorem telescope (n : ℕ) (F : ℕ → ℝ) (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ initial n k, (F (i.val + 1) - F i.val) = F k - F 0 := by
  induction k with
  | zero => simp [initial_zero]
  | succ k ih =>
    let i : Fin n := ⟨k, by omega⟩
    rw [show k + 1 = i.val + 1 from rfl, initial_step i, sum_insert (initial_excludes i)]
    change F (k + 1) - F k + ∑ j ∈ initial n k, (F (j.val + 1) - F j.val) = _
    rw [ih (by omega)]
    ring

private theorem initial_dominance {n : ℕ} (c a b : Fin n → ℝ) (hc : Antitone c)
    (h : ∀ k, k ≤ n → ∑ i ∈ initial n k, a i ≤ ∑ i ∈ initial n k, b i)
    (ht : ∑ i, a i = ∑ i, b i) :
    ∑ i, c i * a i ≤ ∑ i, c i * b i := by
  classical
  let f (k : ℕ) : ℝ := if hk : k < n then c ⟨k, hk⟩ else 0
  let D (k : ℕ) : ℝ := ∑ i ∈ initial n k, (a i - b i)
  have hD (k : ℕ) (hk : k ≤ n) : D k ≤ 0 := by
    simp only [D, sum_sub_distrib, sub_nonpos]
    exact h k hk
  have hDn : D n = 0 := by simp [D, initial_full, sum_sub_distrib, ht]
  -- Summation by parts expresses the objective difference using initial-segment sums.
  have summation (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ initial n k, c i * (a i - b i) =
        f k * D k + ∑ i ∈ initial n k, (f i.val - f (i.val + 1)) * D (i.val + 1) := by
    induction k with
    | zero => simp [D, initial_zero]
    | succ k ih =>
      let i : Fin n := ⟨k, by omega⟩
      have hstep : D (k + 1) = (a i - b i) + D k := by
        change ∑ j ∈ initial n (i.val + 1), (a j - b j) = _
        rw [initial_step, sum_insert (initial_excludes i)]
      have hfk : f k = c i := dif_pos i.isLt
      rw [show initial n (k + 1) = insert i (initial n k) from initial_step i,
        sum_insert (initial_excludes i), sum_insert (initial_excludes i), ih (by omega)]
      change c i * (a i - b i) + (f k * D k + _) =
        f (k + 1) * D (k + 1) + ((f k - f (k + 1)) * D (k + 1) + _)
      rw [hstep, hfk]
      ring
  have hsum : ∑ i ∈ initial n n, (f i.val - f (i.val + 1)) * D (i.val + 1) ≤ 0 := by
    apply sum_nonpos
    intro i _
    by_cases hi : i.val + 1 < n
    · apply mul_nonpos_of_nonneg_of_nonpos _ (hD _ (by omega))
      rw [show f i.val = c i from dif_pos i.isLt,
        show f (i.val + 1) = c ⟨i.val + 1, hi⟩ from dif_pos hi, sub_nonneg]
      exact hc (show i ≤ ⟨i.val + 1, hi⟩ from Nat.le_succ _)
    · have he : i.val + 1 = n := by have := i.isLt; omega
      simp [he, hDn]
  have he := summation n le_rfl
  simp only [hDn, mul_zero, zero_add] at he
  rw [← he, initial_full] at hsum
  simp only [mul_sub, sum_sub_distrib, sub_nonpos] at hsum
  exact hsum

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ}

private theorem integrable_bounded {g : Ω → ℝ} {B : ℝ} (hm : Measurable g)
    (hr : ∀ ω, g ω ∈ Set.Icc 0 B) : Integrable g μ := by
  refine (integrable_const B).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hr ω).1] using (hr ω).2

private theorem integrable_min {S : Ω → ℝ} (hS : Measurable S)
    (hr : ∀ ω, S ω ∈ Set.Icc 0 1) {C : ℝ} (hC : 0 ≤ C) :
    Integrable (fun ω => min (S ω) C) μ :=
  integrable_bounded (hS.min measurable_const)
    (fun ω => ⟨le_min (hr ω).1 hC, (min_le_left _ _).trans (hr ω).2⟩)

private noncomputable def capacity (h : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (k : ℕ) : ℝ :=
  ∑ i ∈ initial n k, h (σ i)

private noncomputable def greedy (h : Fin n → ℝ) (S : Ω → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (ω : Ω) : ℝ :=
  min (S ω) (capacity h σ ((σ.symm i).val + 1)) -
    min (S ω) (capacity h σ (σ.symm i).val)

private theorem capacity_step (h : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    capacity h σ (i.val + 1) = h (σ i) + capacity h σ i.val := by
  simp only [capacity, initial_step, sum_insert (initial_excludes i)]

private theorem greedy_measurable (h : Fin n → ℝ) {S : Ω → ℝ} (hS : Measurable S)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : Measurable (greedy h S σ i) :=
  (hS.min measurable_const).sub (hS.min measurable_const)

private theorem greedy_bounds (h : Fin n → ℝ) (hh : ∀ i, 0 ≤ h i) (S : Ω → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (ω : Ω) :
    greedy h S σ i ω ∈ Set.Icc 0 (h i) := by
  unfold greedy
  rw [capacity_step, σ.apply_symm_apply]
  have hi := hh i
  constructor
  · exact sub_nonneg.mpr (min_le_min_left _ (by linarith))
  · simp only [min_def]
    split_ifs <;> linarith

private theorem greedy_initial (h : Fin n → ℝ) {S : Ω → ℝ} (hS : ∀ ω, 0 ≤ S ω)
    (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) (ω : Ω) :
    ∑ i ∈ initial n k, greedy h S σ (σ i) ω = min (S ω) (capacity h σ k) := by
  simp only [greedy, Equiv.symm_apply_apply]
  rw [telescope n (fun m => min (S ω) (capacity h σ m)) k hk]
  simp [capacity, initial_zero, min_eq_right (hS ω)]

private theorem greedy_total (h : Fin n → ℝ) (ht : ∑ i, h i = 1)
    {S : Ω → ℝ} (hS : ∀ ω, S ω ∈ Set.Icc 0 1)
    (σ : Equiv.Perm (Fin n)) (ω : Ω) :
    ∑ i, greedy h S σ i ω = S ω := by
  have hcap : capacity h σ n = 1 := by
    unfold capacity
    rw [initial_full, Equiv.sum_comp σ h, ht]
  calc
    ∑ i, greedy h S σ i ω = ∑ i, greedy h S σ (σ i) ω :=
      (Equiv.sum_comp σ (fun i => greedy h S σ i ω)).symm
    _ = min (S ω) (capacity h σ n) := by
      simpa only [initial_full] using greedy_initial h (fun ω => (hS ω).1) σ n le_rfl ω
    _ = S ω := by rw [hcap, min_eq_left (hS ω).2]

private def achievable (μ : Measure Ω) (h : Fin n → ℝ) (S : Ω → ℝ) :
    Set (Fin n → ℝ) :=
  {v | ∃ Y : Fin n → Ω → ℝ, (∀ i, Measurable (Y i)) ∧
    (∀ i ω, Y i ω ∈ Set.Icc 0 (h i)) ∧ (∀ ω, ∑ i, Y i ω = S ω) ∧
    ∀ i, (∫ ω, Y i ω ∂μ) = v i}

private theorem achievable_convex (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Fin n → ℝ) (S : Ω → ℝ) : Convex ℝ (achievable μ h S) := by
  rintro v ⟨Y, hYm, hYr, hYt, hY⟩ w ⟨Z, hZm, hZr, hZt, hZ⟩ a b ha hb hab
  refine ⟨fun i ω => a * Y i ω + b * Z i ω, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (measurable_const.mul (hYm i)).add (measurable_const.mul (hZm i))
  · intro i ω
    exact (convex_Icc (0 : ℝ) (h i)) (hYr i ω) (hZr i ω) ha hb hab
  · intro ω
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hYt, hZt, ← add_mul, hab, one_mul]
  · intro i
    rw [integral_add ((integrable_bounded (μ := μ) (hYm i) (hYr i)).const_mul a)
      ((integrable_bounded (μ := μ) (hZm i) (hZr i)).const_mul b), integral_const_mul,
      integral_const_mul, hY, hZ]
    rfl

private theorem sufficient (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h v : Fin n → ℝ) (hh : ∀ i, 0 ≤ h i) (ht : ∑ i, h i = 1)
    (S : Ω → ℝ) (hS : Measurable S) (hSr : ∀ ω, S ω ∈ Set.Icc 0 1)
    (hmean : (∫ ω, S ω ∂μ) = ∑ i, v i)
    (hsub : ∀ A : Finset (Fin n), ∑ i ∈ A, v i ≤ ∫ ω, min (S ω) (∑ i ∈ A, h i) ∂μ) :
    v ∈ achievable μ h S := by
  classical
  let g (σ : Equiv.Perm (Fin n)) (i : Fin n) := ∫ ω, greedy h S σ i ω ∂μ
  have hgMem (σ : Equiv.Perm (Fin n)) : g σ ∈ achievable μ h S :=
    ⟨greedy h S σ, greedy_measurable h hS σ, greedy_bounds h hh S σ, greedy_total h ht hSr σ,
      fun _ => rfl⟩
  -- Every point in the finite convex hull is realized by mixing greedy allocations.
  apply convexHull_min (𝕜 := ℝ) (Set.range_subset_iff.mpr hgMem) (achievable_convex μ h S)
  by_contra hv
  obtain ⟨L, t, hLt, hLv⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (Set.range g)) ((Set.finite_range g).isClosed_convexHull ℝ) hv
  let c (i : Fin n) : ℝ := L (Pi.single i 1)
  have hL (x : Fin n → ℝ) : L x = ∑ i, c i * x i := by
    have he : (∑ i, x i • (Pi.single i (1 : ℝ) : Fin n → ℝ)) = x := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · simp
    conv_lhs => rw [← he]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, c]
    exact sum_congr rfl fun i _ => mul_comm _ _
  let σ := Tuple.sort fun i => -c i
  have hc : Antitone (c ∘ σ) := by
    intro i j hij
    have he := Tuple.monotone_sort (fun i => -c i) hij
    exact neg_le_neg_iff.mp he
  have hgi (i : Fin n) : Integrable (greedy h S σ i) μ :=
    integrable_bounded (greedy_measurable h hS σ i) (greedy_bounds h hh S σ i)
  have hp (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ initial n k, g σ (σ i) = ∫ ω, min (S ω) (capacity h σ k) ∂μ := by
    unfold g
    rw [← integral_finsetSum _ (fun i _ => hgi (σ i))]
    exact congrArg (fun f : Ω → ℝ => ∫ ω, f ω ∂μ)
      (funext (greedy_initial h (fun ω => (hSr ω).1) σ k hk))
  have hparts (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ initial n k, v (σ i) ≤ ∑ i ∈ initial n k, g σ (σ i) := by
    rw [hp k hk]
    have he := hsub ((initial n k).map σ.toEmbedding)
    simpa [capacity, Finset.sum_map] using he
  have htotal : ∑ i, v (σ i) = ∑ i, g σ (σ i) := by
    rw [Equiv.sum_comp σ v, Equiv.sum_comp σ (g σ), ← hmean]
    unfold g
    rw [← integral_finsetSum _ (fun i _ => hgi i)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (greedy_total h ht hSr σ ω).symm)
  have hdom := initial_dominance (c ∘ σ) (v ∘ σ) (g σ ∘ σ) hc hparts htotal
  have hlarge : L v ≤ L (g σ) := by
    rw [hL, hL]
    change ∑ i, (fun j => c j * v j) (σ i) ≤
      ∑ i, (fun j => c j * g σ j) (σ i) at hdom
    rw [Equiv.sum_comp σ (fun j => c j * v j), Equiv.sum_comp σ (fun j => c j * g σ j)] at hdom
    exact hdom
  exact (not_lt_of_ge hlarge) ((hLt (g σ) (subset_convexHull ℝ _ ⟨σ, rfl⟩)).trans hLv)

end OMA.P_mo_377561

open OMA.P_mo_377561
open MeasureTheory Finset

theorem OMA.solution : type_of% @OMA.S_mo_377561.main := by
  classical
  intro Ω _ μ _ n h α S hh ht hα hS hSr
  constructor
  · rintro ⟨X, hXm, hXr, hsum, hX⟩
    have hXi (i : Fin n) : Integrable (X i) μ :=
      integrable_bounded (hXm i) (hXr i)
    have hweighted (A : Finset (Fin n)) :
        (∫ ω, ∑ i ∈ A, h i * X i ω ∂μ) = ∑ i ∈ A, h i * α i := by
      rw [integral_finsetSum _ (fun i _ => (hXi i).const_mul (h i))]
      exact sum_congr rfl fun i _ => by rw [integral_const_mul, hX]
    have hsum' : S =ᵐ[μ] (fun ω => ∑ i, h i * X i ω) :=
      Filter.Eventually.mono hsum (fun _ hω => hω.symm)
    refine ⟨(integral_congr_ae hsum').trans (hweighted univ), fun A => ?_⟩
    rw [← hweighted]
    have hA : 0 ≤ ∑ i ∈ A, h i := sum_nonneg fun i _ => hh i
    refine integral_mono_ae (integrable_finsetSum _ (fun i _ => (hXi i).const_mul (h i)))
      (integrable_min hS hSr hA) ?_
    filter_upwards [hsum] with ω hω
    refine le_min ?_ (sum_le_sum fun i _ => ?_)
    · rw [← hω]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ =>
        mul_nonneg (hh i) (hXr i ω).1
    · simpa using mul_le_mul_of_nonneg_left (hXr i ω).2 (hh i)
  · rintro ⟨hmean, hsub⟩
    obtain ⟨Y, hYm, hYr, hYt, hY⟩ := sufficient μ h (fun i => h i * α i) hh ht S hS hSr hmean hsub
    let X (i : Fin n) (ω : Ω) := if h i = 0 then α i else Y i ω / h i
    have hXY (i : Fin n) (ω : Ω) : h i * X i ω = Y i ω := by
      by_cases he : h i = 0
      · have hy := hYr i ω
        rw [he] at hy
        simp [X, he, le_antisymm hy.2 hy.1]
      · unfold X
        rw [if_neg he, ← mul_div_assoc, mul_div_cancel_left₀ _ he]
    refine ⟨X, ?_, ?_, Filter.Eventually.of_forall fun ω => ?_, ?_⟩
    · intro i
      by_cases he : h i = 0
      · simp [X, he]
      · simpa only [X, if_neg he] using (hYm i).div_const (h i)
    · intro i ω
      by_cases he : h i = 0
      · change (if h i = 0 then α i else Y i ω / h i) ∈ Set.Icc 0 1
        rw [if_pos he]
        exact ⟨(hα i).1.le, (hα i).2.le⟩
      · have hi := lt_of_le_of_ne (hh i) (Ne.symm he)
        change (if h i = 0 then α i else Y i ω / h i) ∈ Set.Icc 0 1
        rw [if_neg he]
        exact ⟨div_nonneg (hYr i ω).1 (hh i), (div_le_one hi).mpr (hYr i ω).2⟩
    · simpa only [hXY] using hYt ω
    · intro i
      by_cases he : h i = 0
      · simp [X, he]
      · simp only [X, if_neg he, integral_div, hY]
        exact mul_div_cancel_left₀ _ he
