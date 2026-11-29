import OMAStatements.S_mo_211289
import Mathlib

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology
open OMA.S_mo_211289

namespace OMA.P_mo_211289

private theorem continuous_empirical {M : Type} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] {f : M → M} (hf : Continuous f) (n : ℕ) :
    Continuous (empirical f n) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro g
  have h (x : M) :
      (∫ y, g y ∂(empirical f n x : Measure M)) =
      (((n + 1 : ℕ) : ℝ≥0∞)⁻¹).toReal *
        ∑ i : Fin (n + 1), g ((f^[i.val]) x) := by
    change (∫ y, g y ∂(((n + 1 : ℕ) : ℝ≥0∞)⁻¹ •
        ∑ i : Fin (n + 1), Measure.dirac ((f^[i.val]) x))) = _
    rw [integral_smul_measure, integral_finsetSum_measure]
    · simp only [smul_eq_mul, integral_dirac]
    · exact fun _ _ => integrable_dirac (by simp)
  simp_rw [h]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    g.continuous.comp (hf.iterate i.val))

private theorem empirical_finite_support {M : Type} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (f : M → M) (n : ℕ) (x : M) :
    ∃ s : Set M, s.Finite ∧ (empirical f n x : Measure M) sᶜ = 0 := by
  let orbit : Fin (n + 1) → M := fun i => (f^[i.val]) x
  refine ⟨range orbit, finite_range orbit, ?_⟩
  change (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (orbit i)) (range orbit)ᶜ = 0
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simp [Measure.dirac_apply]

end OMA.P_mo_211289

open OMA.P_mo_211289

theorem OMA.solution : type_of% @OMA.S_mo_211289.main := by
  classical
  intro d M D _ _ _ _ _ _ metric f μ hf hinv hdense _ hfinite
  let err (n : ℕ) (x : M) : ℝ := dist (metric (empirical f n x)) (metric μ)
  have approx (ε : ℝ) (hε : 0 < ε) :
      ∃ (n : ℕ) (x : M), minimalPeriod f x = n + 1 ∧ err n x < ε := by
    have hμ := hdense μ hinv
    have himage := image_closure_subset_closure_image metric.continuous ⟨μ, hμ, rfl⟩
    obtain ⟨y, ⟨_, ⟨n, x, hperiod, rfl⟩, rfl⟩, hy⟩ :=
      Metric.mem_closure_iff.mp himage ε hε
    exact ⟨n, x, hperiod, by simpa [err, dist_comm] using hy⟩
  have separation (N : ℕ) : ∃ ε > (0 : ℝ), ∀ n < N, ∀ x, ε ≤ err n x := by
    let short : Set D := ⋃ n ∈ Iio N, range (fun x => metric (empirical f n x))
    have hclosed : IsClosed short :=
      ((finite_lt_nat N).isCompact_biUnion fun n _ =>
        isCompact_range (metric.continuous.comp (continuous_empirical hf n))).isClosed
    have hm : metric μ ∈ shortᶜ := by
      intro h
      obtain ⟨n, _, x, heq⟩ : ∃ n ∈ Iio N, ∃ x, metric (empirical f n x) = metric μ := by
        simpa [short, mem_iUnion, mem_range] using h
      obtain ⟨s, hs, hzero⟩ := empirical_finite_support f n x
      rw [metric.injective heq] at hzero
      exact hfinite s hs hzero
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl _ hm
    refine ⟨ε, hε, fun n hn x => le_of_not_gt fun hx => ?_⟩
    apply (hb (show metric (empirical f n x) ∈ Metric.ball (metric μ) ε from hx))
    exact mem_iUnion₂.mpr ⟨n, hn, mem_range_self x⟩
  let errors (N : ℕ) : Set ℝ :=
    {r | r = 1 ∨ ∃ (n : ℕ) (x : M), n + 1 < N ∧
      minimalPeriod f x = n + 1 ∧ r = err n x}
  let γ (N : ℕ) := sInf (errors N)
  have hone (N : ℕ) : (1 : ℝ) ∈ errors N := Or.inl rfl
  have hne (N : ℕ) : (errors N).Nonempty := ⟨1, hone N⟩
  have hbounded (N : ℕ) : BddBelow (errors N) := by
    refine ⟨0, ?_⟩
    rintro _ (rfl | ⟨n, x, _, _, rfl⟩)
    · exact zero_le_one
    · exact dist_nonneg
  have hpos (N : ℕ) : 0 < γ N := by
    obtain ⟨ε, hε, hsep⟩ := separation N
    refine (lt_min zero_lt_one hε).trans_le (le_csInf (hne N) ?_)
    rintro _ (rfl | ⟨n, x, hn, _, rfl⟩)
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hsep n (by omega) x)
  refine ⟨γ, fun n => (hpos n).le, ?_, ?_⟩
  · rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans (hpos n), ?_⟩
    intro b hb
    obtain ⟨n, x, hp, hx⟩ := approx b hb
    filter_upwards [eventually_ge_atTop (n + 2)] with N hN
    exact (csInf_le (hbounded N) (Or.inr ⟨n, x, by omega, hp, rfl⟩)).trans_lt hx
  · intro N
    let good (n : ℕ) : Prop := ∃ x, minimalPeriod f x = n + 1 ∧ err n x < γ (N + 1)
    have hex : ∃ n, good n := approx _ (hpos (N + 1))
    obtain ⟨x, hp, hx⟩ := Nat.find_spec hex
    have hlarge : N < Nat.find hex + 1 := by
      by_contra! hsmall
      exact (not_lt_of_ge (csInf_le (hbounded (N + 1))
        (Or.inr ⟨Nat.find hex, x, by omega, hp, rfl⟩))) hx
    refine ⟨Nat.find hex, x, hlarge, hp, hx.trans_le ?_⟩
    refine le_csInf (hne (Nat.find hex + 1)) ?_
    rintro _ (rfl | ⟨n, y, hn, hp', rfl⟩)
    · exact csInf_le (hbounded (N + 1)) (hone (N + 1))
    · exact le_of_not_gt fun hy => Nat.find_min hex (by omega) ⟨y, hp', hy⟩
