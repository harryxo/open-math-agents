import OMAStatements.S_mo_235272
import Mathlib

namespace OMA.P_mo_235272

open OMA.S_mo_235272 Filter Set Topology

private noncomputable def step (s : NNReal) : Path := fun x => if s ≤ x then 1 else 0

private theorem step_left_zero {s x : NNReal} (h : x ≤ s) :
    Tendsto (step s) (𝓝[<] x) (𝓝 0) := by
  apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
  filter_upwards [@self_mem_nhdsWithin _ _ x (Iio x)] with y hy
  simp [step, not_le_of_gt (lt_of_lt_of_le hy h)]

private theorem inJ_step (s : NNReal) : InJ (step s) := by
  constructor
  · intro x
    by_cases h : s ≤ x
    · change Tendsto (step s) (𝓝[Ici x] x) (𝓝 (step s x))
      rw [show step s x = 1 by simp [step, h]]
      apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
      filter_upwards [@self_mem_nhdsWithin _ _ x (Ici x)] with y hy
      simp [step, h.trans (show x ≤ y from hy)]
    · have hx : x < s := lt_of_not_ge h
      change Tendsto (step s) (𝓝[Ici x] x) (𝓝 (step s x))
      rw [show step s x = 0 by simp [step, h]]
      apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx)] with y hy
      simp [step, not_le_of_gt (show y < s from hy)]
  · intro x _
    by_cases h : x ≤ s
    · exact ⟨0, step_left_zero h⟩
    · refine ⟨1, (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge h))] with y hy
      simp [step, (show s < y from hy).le]

private theorem inJ_add {f g : Path} (hf : InJ f) (hg : InJ g) : InJ (f + g) := by
  refine ⟨fun x => (hf.1 x).add (hg.1 x), ?_⟩
  intro x hx
  obtain ⟨a, ha⟩ := hf.2 x hx
  obtain ⟨b, hb⟩ := hg.2 x hx
  exact ⟨a + b, ha.add hb⟩

private theorem inJ_sub {f g : Path} (hf : InJ f) (hg : InJ g) : InJ (f - g) := by
  refine ⟨fun x => (hf.1 x).sub (hg.1 x), ?_⟩
  intro x hx
  obtain ⟨a, ha⟩ := hf.2 x hx
  obtain ⟨b, hb⟩ := hg.2 x hx
  exact ⟨a - b, ha.sub hb⟩

private noncomputable def endpoint (t : NNReal) (n : ℕ) : NNReal := t + 1 / ((n : NNReal) + 1)

private noncomputable def pulse (t : NNReal) (n : ℕ) : Path := step t - step (endpoint t n)

private theorem pulse_at (t : NNReal) (n : ℕ) : pulse t n t = 1 := by
  have ht : t < endpoint t n := by
    unfold endpoint
    exact lt_add_of_pos_right _ (by positivity)
  simp [pulse, step, not_le_of_gt ht]

private theorem pulse_eventually_zero {t x : NNReal} (hx : x ≠ t) :
    ∀ᶠ n : ℕ in atTop, pulse t n x = 0 := by
  rcases lt_or_gt_of_ne hx with hxt | htx
  · apply Eventually.of_forall
    intro n
    have ht : t ≤ endpoint t n := by
      unfold endpoint
      exact le_add_of_nonneg_right (by positivity)
    simp [pulse, step, not_le_of_gt hxt, not_le_of_gt (hxt.trans_le ht)]
  · have hlim : Tendsto (endpoint t) atTop (𝓝 t) := by
      change Tendsto (fun n : ℕ => t + 1 / ((n : NNReal) + 1)) atTop (𝓝 t)
      simpa only [add_zero] using
        (tendsto_const_nhds (x := t)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := NNReal))
    filter_upwards [hlim.eventually (Iio_mem_nhds htx)] with n hn
    simp [pulse, step, htx.le, (show endpoint t n < x from hn).le]

private theorem preserves_continuity_left {f g : Path} (hf : InJ f) (hg : InJ g)
    (h : AdditionPreservesAt f g) {t : NNReal} (ht : ContinuousAt (f + g) t) :
    ContinuousAt f t := by
  by_contra hft
  -- The perturbation persists at t and eventually vanishes at every other point.
  let u : ℕ → Path := fun n => f + pulse t n
  have hu : ∀ n, InJ (u n) := fun n =>
    inJ_add hf (inJ_sub (inJ_step t) (inJ_step (endpoint t n)))
  have huf : Converges u f := by
    intro x hx
    apply (tendsto_const_nhds (x := f x)).congr'
    have hxt : x ≠ t := fun hxt => hft (hxt ▸ hx)
    filter_upwards [pulse_eventually_zero hxt] with n hn
    simp [u, hn]
  have hout := h u (fun _ => g) hu (fun _ => hg) huf
      (fun x _ => tendsto_const_nhds) t ht
  have hconst : Tendsto (fun n => (u n + g) t) atTop (𝓝 ((f + g) t + 1)) := by
    apply (tendsto_const_nhds (x := (f + g) t + 1)).congr'
    apply Eventually.of_forall
    intro n
    simp only [u, Pi.add_apply, pulse_at]
    ring
  linarith [tendsto_nhds_unique hout hconst]

private theorem addition_iff {f g : Path} (hf : InJ f) (hg : InJ g) :
    AdditionPreservesAt f g ↔
      ∀ t, ContinuousAt (f + g) t → ContinuousAt f t ∧ ContinuousAt g t := by
  constructor
  · intro h t ht
    have hs : AdditionPreservesAt g f := by
      intro u v hu hv hug hvf
      have h' := h v u hv hu hvf hug
      have hseq : (fun n => v n + u n) = (fun n => u n + v n) :=
        funext fun n => add_comm (v n) (u n)
      rwa [hseq, add_comm f g] at h'
    exact ⟨preserves_continuity_left hf hg h ht,
      preserves_continuity_left hg hf hs (by rwa [add_comm g f])⟩
  · intro h u v _ _ huf hvg t ht
    obtain ⟨hft, hgt⟩ := h t ht
    exact (huf t hft).add (hvg t hgt)

theorem addition_fails_somewhere :
    ¬ ∀ (f g : Path), InJ f → InJ g → AdditionPreservesAt f g := by
  intro h
  let f := step 1
  let g : Path := 0 - f
  have hf : InJ f := inJ_step 1
  have hz : InJ (0 : Path) :=
    ⟨fun _ => continuousWithinAt_const, fun _ _ => ⟨0, tendsto_const_nhds⟩⟩
  have hg : InJ g := inJ_sub hz hf
  have hsum : f + g = 0 := by simp [g]
  have ht : ContinuousAt (f + g) (1 : NNReal) := by
    rw [hsum]
    exact continuousAt_const
  have hft := preserves_continuity_left hf hg (h f g hf hg) ht
  have hl := hft.continuousWithinAt (s := Iio (1 : NNReal))
  have : (𝓝[<] (1 : NNReal)).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨0, by norm_num⟩
  have heq := tendsto_nhds_unique (step_left_zero (le_refl (1 : NNReal))) hl.tendsto
  norm_num [f, step] at heq

theorem result :
    (¬ ∀ (f g : Path), InJ f → InJ g → AdditionPreservesAt f g) ∧
    ∀ (f g : Path), InJ f → InJ g → (AdditionPreservesAt f g ↔
      ∀ t, ContinuousAt (f + g) t → ContinuousAt f t ∧ ContinuousAt g t) :=
  ⟨addition_fails_somewhere, fun _ _ hf hg => addition_iff hf hg⟩

end OMA.P_mo_235272

theorem OMA.solution : type_of% @OMA.S_mo_235272.main := by
  exact OMA.P_mo_235272.result
