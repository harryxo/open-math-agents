import OMAStatements.S_mo_135927
import Mathlib

namespace OMA.P_mo_135927

open MeasureTheory Set OMA.S_mo_135927
open scoped ENNReal

private noncomputable def frequencyValue (t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * (t * Real.sqrt 2))

private theorem not_minimum (t : ℝ) (ht : ∀ u, frequencyValue t ≤ frequencyValue u) : False := by
  let g : ℝ → ℝ := fun x => Real.cos (2 * Real.pi * (x + Real.sqrt 2 / 2))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hd : Dense (AddSubgroup.closure ({Real.sqrt 2, 1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_sqrt_two)
  have hs : (AddSubgroup.closure ({Real.sqrt 2, 1} : Set ℝ) : Set ℝ) ⊆
      {x | frequencyValue t ≤ -1 + g x} := by
    intro x hx
    obtain ⟨k, l, rfl⟩ := AddSubgroup.mem_closure_pair.mp hx
    have h1 : Real.cos (2 * Real.pi * ((k : ℝ) + 1 / 2)) = -1 := by
      rw [show 2 * Real.pi * ((k : ℝ) + 1 / 2) = k * (2 * Real.pi) + Real.pi by ring]
      exact Real.cos_int_mul_two_pi_add_pi k
    have h2 : g (k • Real.sqrt 2 + l • (1 : ℝ)) =
        Real.cos (2 * Real.pi * (((k : ℝ) + 1 / 2) * Real.sqrt 2)) := by
      dsimp [g]
      rw [show 2 * Real.pi * (k • Real.sqrt 2 + l • (1 : ℝ) + Real.sqrt 2 / 2) =
          2 * Real.pi * (((k : ℝ) + 1 / 2) * Real.sqrt 2) + l * (2 * Real.pi) by
        simp only [zsmul_eq_mul]; ring, Real.cos_add_int_mul_two_pi]
    simpa only [mem_ofPred_eq, h2, ← h1, frequencyValue] using ht ((k : ℝ) + 1 / 2)
  have hc : IsClosed {x | frequencyValue t ≤ -1 + g x} :=
    isClosed_le continuous_const (continuous_const.add hg)
  have hlim := closure_minimal hs hc (hd (1 / 2 - Real.sqrt 2 / 2))
  have hg₀ : g (1 / 2 - Real.sqrt 2 / 2) = -1 := by
    dsimp [g]
    rw [show 2 * Real.pi * (1 / 2 - Real.sqrt 2 / 2 + Real.sqrt 2 / 2) = Real.pi by ring,
      Real.cos_pi]
  change frequencyValue t ≤ -1 + g (1 / 2 - Real.sqrt 2 / 2) at hlim
  rw [hg₀] at hlim
  have hb1 := Real.neg_one_le_cos (2 * Real.pi * t)
  have hb2 := Real.neg_one_le_cos (2 * Real.pi * (t * Real.sqrt 2))
  unfold frequencyValue at hlim
  obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp (show Real.cos (2 * Real.pi * t) = -1 by linarith)
  obtain ⟨l, hl⟩ := Real.cos_eq_neg_one_iff.mp
    (show Real.cos (2 * Real.pi * (t * Real.sqrt 2)) = -1 by linarith)
  have hπ : 0 < Real.pi := Real.pi_pos
  have hkt : (2 * (k : ℝ) + 1) / 2 = t := by
    apply (mul_right_cancel₀ hπ.ne' : _ * Real.pi = _ * Real.pi → _)
    linear_combination hk / 2
  have hlt : (2 * (l : ℝ) + 1) / 2 = t * Real.sqrt 2 := by
    apply (mul_right_cancel₀ hπ.ne' : _ * Real.pi = _ * Real.pi → _)
    linear_combination hl / 2
  have hk₀ : (2 * (k : ℝ) + 1) ≠ 0 := by
    exact_mod_cast (show 2 * k + 1 ≠ 0 by omega)
  apply irrational_sqrt_two.ne_rational (2 * l + 1) (2 * k + 1)
  rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  apply (eq_div_iff hk₀).2
  linear_combination (2 * Real.sqrt 2) * hkt - 2 * hlt

private def point (a : ℝ) : Space 1 := PiLp.single 2 0 a

private theorem neg_point (a : ℝ) : -point a = point (-a) := by
  simp [point, PiLp.single_neg]

private noncomputable def atoms (a : ℝ) : Measure (Space 1) :=
  Measure.dirac (point a) + Measure.dirac (point (-a))

private theorem map_atoms (a : ℝ) :
    (atoms a).map (fun x => -x) = atoms a := by
  rw [atoms, Measure.map_add _ _ (by fun_prop), Measure.map_dirac' (by fun_prop),
    Measure.map_dirac' (by fun_prop)]
  simp [neg_point, add_comm]

private theorem integral_atoms (a : ℝ) (x : Space 1) :
    ∫ y, Real.cos (2 * Real.pi * inner ℝ x y) ∂atoms a =
      2 * Real.cos (2 * Real.pi * (x 0 * a)) := by
  rw [atoms, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp only [integral_dirac, point, EuclideanSpace.inner_single_right, conj_trivial, neg_mul,
    mul_neg, Real.cos_neg, two_mul, mul_comm a]

private noncomputable def exampleMeasure : Measure (Space 1) :=
  (4 : ℝ≥0∞)⁻¹ • (atoms 1 + atoms (Real.sqrt 2))

private theorem example_transform (x : Space 1) :
    transform exampleMeasure x = frequencyValue (x 0) / 2 := by
  have hi (a : ℝ) : Integrable (fun y => Real.cos (2 * Real.pi * inner ℝ x y)) (atoms a) :=
    (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
  rw [transform, exampleMeasure, integral_smul_measure, integral_add_measure (hi _) (hi _),
    integral_atoms, integral_atoms]
  simp [frequencyValue, ENNReal.toReal_inv]
  ring

private theorem counterexample : ¬ (type_of% @OMA.S_mo_135927.main) := by
  intro h
  let P : Set (Space 1) := Metric.closedBall 0 2
  have hP : IsCompact P := isCompact_closedBall 0 2
  have hV : Convex ℝ P := convex_closedBall 0 2
  have hI : (interior P).Nonempty :=
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num))⟩
  have hS (x : Space 1) : x ∈ P ↔ -x ∈ P := by
    simp [P, Metric.mem_closedBall, dist_zero_right]
  have hpt {a : ℝ} (ha : |a| ≤ 2) : point a ∈ P := by
    simpa [P, Metric.mem_closedBall, dist_zero_right, point, PiLp.norm_single, Real.norm_eq_abs]
      using ha
  have hsqrt : |Real.sqrt 2| ≤ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  have hatom {a : ℝ} (ha : |a| ≤ 2) : atoms a Pᶜ = 0 := by
    have hp : point a ∈ P := hpt ha
    have hn : point (-a) ∈ P := hpt (by simpa using ha)
    simp [atoms, Measure.add_apply, hp, hn]
  have hsupport : exampleMeasure Pᶜ = 0 := by
    simp [exampleMeasure, Measure.smul_apply, Measure.add_apply, hatom hsqrt,
      hatom (a := 1) (by norm_num)]
  have hr : exampleMeasure.map (fun x => -x) = exampleMeasure := by
    simp [exampleMeasure, Measure.map_add _ _ (show Measurable (fun x : Space 1 => -x) by fun_prop),
      map_atoms]
  have hprob : IsProbabilityMeasure exampleMeasure := by
    constructor
    rw [exampleMeasure, Measure.smul_apply, smul_eq_mul]
    norm_num [atoms, Measure.add_apply, ENNReal.inv_mul_cancel]
  obtain ⟨x, hx⟩ := @h 1 P hP hV hI hS exampleMeasure hprob hsupport hr
  apply not_minimum (x 0)
  intro t
  have ht := hx (point t)
  simp only [example_transform, point, PiLp.single_apply, ↓reduceIte] at ht
  linarith

end OMA.P_mo_135927

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135927.main) := by
  exact OMA.P_mo_135927.counterexample
