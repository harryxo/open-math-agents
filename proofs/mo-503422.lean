import OMAStatements.S_mo_503422
import Mathlib

namespace OMA.P_mo_503422

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

private abbrev Prefix := Σ n : ℕ, (Fin n → ℕ)

private def extend (s : Prefix) (j : ℕ) : Prefix :=
  ⟨s.1 + 1, Fin.snoc s.2 j⟩

private def cylinder (s : Prefix) : Set (ℕ → ℕ) :=
  {a | ∀ i : Fin s.1, a i = s.2 i}

private theorem mem_cylinder_extend {s : Prefix} {a : ℕ → ℕ} (ha : a ∈ cylinder s) :
    a ∈ cylinder (extend s (a s.1)) := by
  change ∀ i : Fin (s.1 + 1), a i = Fin.snoc (α := fun _ ↦ ℕ) s.2 (a s.1) i
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simpa using ha j

private theorem branch_limit {Y : Type*} [MetricSpace Y]
    {g : (ℕ → ℕ) → Y} (hg : Continuous g) {x : Y}
    (s : ℕ → Prefix) (next : Prefix → ℕ)
    (hzero : s 0 = ⟨0, Fin.elim0⟩)
    (hstep : ∀ n, s (n + 1) = extend (s n) (next (s n)))
    (hx : ∀ n, x ∈ closure (g '' cylinder (s n))) : x ∈ range g := by
  have hlen (n : ℕ) : (s n).1 = n := by
    induction n with
    | zero => rw [hzero]
    | succ n ih => simp [hstep, extend, ih]
  let a : ℕ → ℕ := fun n ↦ next (s n)
  have ha (n : ℕ) : a ∈ cylinder (s n) := by
    induction n with
    | zero =>
      rw [hzero]
      intro i
      exact Fin.elim0 i
    | succ n ih =>
      rw [hstep]
      change ∀ i : Fin ((s n).1 + 1),
        a i = Fin.snoc (α := fun _ ↦ ℕ) (s n).2 (next (s n)) i
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last, Fin.val_last, hlen n]
      · simpa using ih j
  have hnear (n : ℕ) : ∃ b ∈ cylinder (s n), dist (g b) x < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨b, hb, rfl⟩, hd⟩ :=
      Metric.mem_closure_iff.mp (hx n) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨b, hb, by rwa [dist_comm]⟩
  choose b hb hd using hnear
  have hbLimit : Tendsto b atTop (𝓝 a) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [nhds_discrete, tendsto_pure]
    filter_upwards [eventually_gt_atTop i] with n hi
    let j : Fin (s n).1 := ⟨i, by rwa [hlen n]⟩
    simpa only [j] using (hb n j).trans (ha n j).symm
  have hgLimit : Tendsto (g ∘ b) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨a, tendsto_nhds_unique ((hg.tendsto a).comp hbLimit) hgLimit⟩

private theorem nullMeasurableAnalytic {Y : Type*} [TopologicalSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {S : Set Y}
    (hS : AnalyticSet S) : NullMeasurableSet S μ := by
  classical
  rw [AnalyticSet] at hS
  rcases hS with rfl | ⟨g, hg, rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  let A (s : Prefix) := g '' cylinder s
  -- Keep the measurable envelope inside the closure of the cylinder image.
  let C (s : Prefix) := toMeasurable μ (A s) ∩ closure (A s)
  have hC (s : Prefix) : MeasurableSet (C s) :=
    (measurableSet_toMeasurable μ _).inter isClosed_closure.measurableSet
  have hAC (s : Prefix) : A s ⊆ C s :=
    subset_inter (subset_toMeasurable μ _) subset_closure
  have hCMeasure (s : Prefix) : μ (C s) = μ (A s) := by
    refine le_antisymm ?_ (measure_mono (hAC s))
    exact (measure_mono inter_subset_left).trans_eq (measure_toMeasurable _)
  let U (s : Prefix) := ⋃ j : ℕ, C (extend s j)
  have hU (s : Prefix) : MeasurableSet (U s) := MeasurableSet.iUnion fun j ↦ hC (extend s j)
  have hAU (s : Prefix) : A s ⊆ U s := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_iUnion.mpr ⟨a s.1, hAC _ ⟨a, mem_cylinder_extend ha, rfl⟩⟩
  have hCover (s : Prefix) : ∀ᵐ x ∂μ, x ∈ C s → x ∈ U s := by
    have hInter : μ (C s ∩ U s) = μ (C s) := by
      refine le_antisymm (measure_mono inter_subset_left) ?_
      rw [hCMeasure]
      exact measure_mono (subset_inter (hAC s) (hAU s))
    have hNull : μ (C s \ U s) = 0 := by
      apply (ENNReal.add_left_inj (measure_ne_top μ (C s))).mp
      simpa only [hInter, zero_add] using measure_sdiff_add_inter (C s) (hU s) (μ := μ)
    have hDiff : {x | ¬ (x ∈ C s → x ∈ U s)} = C s \ U s := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Classical.not_imp]
    rw [ae_iff, hDiff]
    exact hNull
  let root : Prefix := ⟨0, Fin.elim0⟩
  refine ⟨C root, hC root, ?_⟩
  filter_upwards [ae_all_iff.mpr hCover] with x hx
  apply propext
  change x ∈ range g ↔ x ∈ C root
  constructor
  · rintro ⟨a, rfl⟩
    have hRoot : a ∈ cylinder root := by
      intro i
      exact Fin.elim0 i
    exact hAC root ⟨a, hRoot, rfl⟩
  · intro hxRoot
    let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
    let next (s : Prefix) : ℕ :=
      if h : ∃ j, x ∈ C (extend s j) then Classical.choose h else 0
    let s : ℕ → Prefix := Nat.rec root (fun _ p ↦ extend p (next p))
    have hmem (n : ℕ) : x ∈ C (s n) := by
      induction n with
      | zero => exact hxRoot
      | succ n ih =>
        have h : ∃ j, x ∈ C (extend (s n) j) := mem_iUnion.mp (hx (s n) ih)
        change x ∈ C (extend (s n) (next (s n)))
        rw [show next (s n) = Classical.choose h from dif_pos h]
        exact Classical.choose_spec h
    exact branch_limit hg s next rfl (fun _ ↦ rfl) (fun n ↦ (hmem n).2)

private noncomputable def average (a : ℕ → ℂ) (z : ℂ) (N : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, a n * z ^ (n + 1)

set_option maxHeartbeats 800000 in
private theorem nullMeasurableConvergence {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {T : X → X} {f : X → ℂ}
    (hT : Measurable T) (hf : Measurable f) :
    NullMeasurableSet {x | OMA.S_mo_503422.ConvergesForEveryPhase T f x} μ := by
  let path (x : X) (n : ℕ) := f (T^[n + 1] x)
  have hp : Measurable path := measurable_pi_lambda _ fun n ↦ hf.comp (hT.iterate _)
  let B : Set ((ℕ → ℂ) × ℂ) :=
    {w | ‖w.2‖ = 1 ∧ ¬ ∃ l : ℂ, Tendsto (fun N ↦ average w.1 w.2 N) atTop (𝓝 l)}
  have hAvg (N : ℕ) : Measurable (fun w : (ℕ → ℂ) × ℂ ↦ average w.1 w.2 N) := by
    unfold average
    have hEval (n : ℕ) : Measurable (fun w : (ℕ → ℂ) × ℂ ↦ w.1 n) :=
      (measurable_pi_apply n).comp measurable_fst
    fun_prop
  have hB : MeasurableSet B := by
    have hPhase : MeasurableSet {w : (ℕ → ℂ) × ℂ | ‖w.2‖ = 1} :=
      measurableSet_eq_fun measurable_snd.norm measurable_const
    exact hPhase.inter (measurableSet_exists_tendsto hAvg).compl
  have hb : NullMeasurableSet (Prod.fst '' B) (μ.map path) :=
    nullMeasurableAnalytic _ (hB.analyticSet.image_of_continuous continuous_fst)
  have hp' : MeasurePreserving path μ (μ.map path) := ⟨hp, rfl⟩
  have hSet : {x | OMA.S_mo_503422.ConvergesForEveryPhase T f x} =
      (path ⁻¹' (Prod.fst '' B))ᶜ := by
    ext x
    change OMA.S_mo_503422.ConvergesForEveryPhase T f x ↔ path x ∉ Prod.fst '' B
    constructor
    · rintro hx ⟨⟨a, z⟩, hbad, heq⟩
      change a = path x at heq
      subst a
      exact hbad.2 (hx z hbad.1)
    · intro hx z hz
      by_contra hn
      exact hx ⟨(path x, z), ⟨hz, hn⟩, rfl⟩
  rw [hSet]
  exact (hb.preimage hp'.quasiMeasurePreserving).compl

private theorem ae_comp_of_nullMeasurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {κ : Kernel X X} {p : X → Prop}
    (hMix : κ ∘ₘ μ = μ) (hp : NullMeasurableSet {x | p x} μ)
    (hComponents : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, p y) : ∀ᵐ x ∂μ, p x := by
  obtain ⟨S, hS, heq⟩ := hp
  have heqC : ∀ᵐ x ∂μ, {y | p y} =ᵐ[κ x] S := by
    apply Measure.ae_ae_of_ae_comp
    simpa only [hMix, Filter.EventuallyEq] using heq
  have hSComponents : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, y ∈ S := by
    filter_upwards [heqC, hComponents] with x hx h
    filter_upwards [hx, h] with y hy hpy
    exact (iff_of_eq hy).mp hpy
  have hSFull := Measure.ae_comp_of_ae_ae (p := fun y ↦ y ∈ S) (by simpa using hS)
    hSComponents
  rw [hMix] at hSFull
  filter_upwards [hSFull, heq] with x hx h
  exact (iff_of_eq h).mpr hx

end OMA.P_mo_503422

open Filter MeasureTheory ProbabilityTheory OMA.P_mo_503422
open scoped Topology ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_503422.main := by
  intro X _ μ _ T f κ _ hT hf hMix _ hComponent
  let g := hf.aestronglyMeasurable.mk f
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hOrb : ∀ᵐ x ∂μ, ∀ n : ℕ, f (T^[n + 1] x) = g (T^[n + 1] x) :=
    ae_all_iff.mpr fun n ↦ (hT.iterate (n + 1)).quasiMeasurePreserving.ae
      hf.aestronglyMeasurable.ae_eq_mk
  have hEq : ∀ᵐ x ∂μ,
      OMA.S_mo_503422.ConvergesForEveryPhase T f x ↔
        OMA.S_mo_503422.ConvergesForEveryPhase T g x :=
    hOrb.mono fun x hx ↦ by simp only [OMA.S_mo_503422.ConvergesForEveryPhase, hx]
  have hEqComponent : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x,
      OMA.S_mo_503422.ConvergesForEveryPhase T f y ↔
        OMA.S_mo_503422.ConvergesForEveryPhase T g y := by
    apply Measure.ae_ae_of_ae_comp
    simpa only [hMix] using hEq
  have hComponentG : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, OMA.S_mo_503422.ConvergesForEveryPhase T g y := by
    filter_upwards [hEqComponent, hComponent] with x hx h
    filter_upwards [hx, h] with y hy hfy using hy.mp hfy
  have hFull := ae_comp_of_nullMeasurable μ hMix
    (nullMeasurableConvergence μ hT.measurable hg) hComponentG
  filter_upwards [hEq, hFull] with x hx h using hx.mpr h
