import OMAStatements.S_mo_495234
import Mathlib

namespace OMA.P_mo_495234

open MeasureTheory OMA.S_mo_495234
open scoped ENNReal

private theorem coupling_bound {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) : wassersteinInfinity μ ν ≤ homeomorphismDistance μ ν := by
  unfold homeomorphismDistance
  refine le_iInf fun h => le_iInf fun hh => ?_
  letI : MeasurableSpace (X × X) := borel (X × X)
  letI : BorelSpace (X × X) := ⟨rfl⟩
  let f : X → X × X := fun x => (x, h x)
  have hf : Measurable f := (continuous_id.prodMk h.continuous).measurable
  have hfst : (μ.map f).map Prod.fst = μ := by
    rw [Measure.map_map continuous_fst.measurable hf]
    exact Measure.map_id
  have hsnd : (μ.map f).map Prod.snd = ν := by
    rw [Measure.map_map continuous_snd.measurable hf]
    exact hh.2
  unfold wassersteinInfinity
  refine iInf_le_of_le (μ.map f) (iInf_le_of_le ⟨hfst, hsnd⟩ ?_)
  refine essSup_le_of_ae_le _ ?_ (by isBoundedDefault)
  change ∀ᵐ p ∂μ.map f, edist p.1 p.2 ≤ ⨆ x, edist (h x) x
  have hcost : Continuous (fun p : X × X => edist p.1 p.2) :=
    continuous_fst.edist continuous_snd
  rw [ae_map_iff hf.aemeasurable (measurableSet_le hcost.measurable measurable_const)]
  exact ae_of_all μ fun x => (edist_comm x (h x)).trans_le (le_iSup (fun y => edist (h y) y) x)

private noncomputable def atom {X : Type*} [MeasurableSpace X] (w : ℕ) (x : X) : Measure X :=
  ((w : ℝ≥0∞) / 8) • Measure.dirac x

private theorem atom_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) (w : ℕ) (x : X) :
    (atom w x).map f = atom w (f x) := by
  simp [atom, Measure.map_smul, Measure.map_dirac' hf]

private theorem atom_add {X : Type*} [MeasurableSpace X] (w v : ℕ) (x : X) :
    atom w x + atom v x = atom (w + v) x := by
  simp [atom, Nat.cast_add, ENNReal.add_div, add_smul]

open Classical in
private theorem atom_apply {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (w : ℕ) (x : X) (s : Set X) :
    atom w x s = if x ∈ s then (w : ℝ≥0∞) / 8 else 0 := by
  classical
  by_cases hx : x ∈ s
  · simp [atom, Measure.smul_apply, Measure.dirac_apply_of_mem hx, hx]
  · simp [atom, Measure.smul_apply, Measure.dirac_apply, Set.indicator_apply, hx]

private theorem atom_eq_zero {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {w : ℕ} (hw : w ≠ 0) (x : X) (s : Set X) : atom w x s = 0 ↔ x ∉ s := by
  classical
  rw [atom_apply]
  have h : (w : ℝ≥0∞) / 8 ≠ 0 :=
    ENNReal.div_ne_zero.2 ⟨by exact_mod_cast hw, ENNReal.natCast_ne_top _⟩
  by_cases hx : x ∈ s <;> simp [hx, h]

private theorem atom_ae {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : X → Prop} {x : X} (w : ℕ) (h : P x) : ∀ᵐ y ∂atom w x, P y := by
  unfold atom
  exact Measure.ae_smul_measure (μ := Measure.dirac x) (by simpa using h) _

private noncomputable def a : UnitCircle := ⟨1, by simp [Metric.mem_sphere, dist_zero_right]⟩
private noncomputable def b : UnitCircle := ⟨Complex.I, by simp [Metric.mem_sphere, dist_zero_right]⟩
private noncomputable def c : UnitCircle := ⟨-1, by simp [Metric.mem_sphere, dist_zero_right]⟩

private theorem a_ne_b : a ≠ b := by
  intro h
  have he := congrArg (fun z : UnitCircle => (z : ℂ).re) h
  norm_num [a, b] at he

private theorem a_ne_c : a ≠ c := by
  intro h
  have he := congrArg (fun z : UnitCircle => (z : ℂ).re) h
  norm_num [a, c] at he

private theorem b_ne_c : b ≠ c := by
  intro h
  have he := congrArg (fun z : UnitCircle => (z : ℂ).re) h
  norm_num [b, c] at he

private noncomputable def reflected (z : UnitCircle) : UnitCircle :=
  ⟨-(star (z : ℂ)), by simpa [Metric.mem_sphere, dist_zero_right] using z.property⟩

private theorem reflected_involutive : Function.Involutive reflected := by
  intro z
  apply Subtype.ext
  change -star (-star (z : ℂ)) = z
  simp

private noncomputable def reflection : UnitCircle ≃ₜ UnitCircle where
  toFun := reflected
  invFun := reflected
  left_inv := reflected_involutive
  right_inv := reflected_involutive
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop

private theorem reflection_a : reflection a = c := by
  apply Subtype.ext
  change -star (1 : ℂ) = -1
  simp

private theorem reflection_b : reflection b = b := by
  apply Subtype.ext
  change -star Complex.I = Complex.I
  simp [Complex.star_def]

private theorem reflection_c : reflection c = a := by
  apply Subtype.ext
  change -star (-1 : ℂ) = 1
  simp

private noncomputable def μ : Measure UnitCircle := atom 1 a + atom 4 b + atom 3 c
private noncomputable def ν : Measure UnitCircle := atom 1 c + atom 4 b + atom 3 a

private theorem μ_prob : IsProbabilityMeasure μ := by
  constructor
  simp only [μ, Measure.add_apply, atom_apply, Set.mem_univ, if_true]
  rw [← ENNReal.add_div, ← ENNReal.add_div]
  have hsum : ((1 : ℕ) : ℝ≥0∞) + ((4 : ℕ) : ℝ≥0∞) + ((3 : ℕ) : ℝ≥0∞) = 8 := by
    norm_num
  rw [hsum]
  exact ENNReal.div_self (by norm_num) (by norm_num)

private theorem μ_map_reflection : μ.map reflection = ν := by
  have hm : Measurable reflection := reflection.continuous.measurable
  simp only [μ, ν, Measure.map_add _ _ hm, atom_map hm, reflection_a, reflection_b, reflection_c]

private theorem same_nulls (s : Set UnitCircle) : μ s = 0 ↔ ν s = 0 := by
  simp only [μ, ν, Measure.add_apply, add_eq_zero, atom_eq_zero (by decide : (1 : ℕ) ≠ 0),
    atom_eq_zero (by decide : (4 : ℕ) ≠ 0), atom_eq_zero (by decide : (3 : ℕ) ≠ 0)]
  tauto

private theorem must_move_a (h : UnitCircle ≃ₜ UnitCircle) (hm : μ.map h = ν) :
    h a = c := by
  have hpre : (h : UnitCircle → UnitCircle) ⁻¹' {h a} = {a} := by
    ext z
    simp [h.injective.eq_iff]
  have he : ν {h a} = (1 : ℝ≥0∞) / 8 := by
    rw [← hm, Measure.map_apply h.continuous.measurable (measurableSet_singleton _), hpre]
    simp [μ, Measure.add_apply, atom_apply, a_ne_b.symm, a_ne_c.symm]
  by_contra hc
  by_cases ha : h a = a
  · rw [ha] at he
    have hv := congrArg ENNReal.toReal he
    norm_num [ν, Measure.add_apply, atom_apply, a_ne_c.symm, a_ne_b.symm] at hv
  by_cases hb : h a = b
  · rw [hb] at he
    have hv := congrArg ENNReal.toReal he
    norm_num [ν, Measure.add_apply, atom_apply, b_ne_c.symm, a_ne_b] at hv
  have hv := congrArg ENNReal.toReal he
  norm_num [ν, Measure.add_apply, atom_apply, Ne.symm ha, Ne.symm hb, Ne.symm hc] at hv

private theorem antipodal_dist : edist c a = ENNReal.ofReal 2 := by
  rw [edist_dist]
  congr 1
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖(-1 : ℂ) - 1‖ = 2
  have he : (-1 : ℂ) - 1 = ((-2 : ℝ) : ℂ) := by push_cast <;> ring
  rw [he, Complex.norm_real]
  norm_num

private theorem lower_bound : ENNReal.ofReal 2 ≤ homeomorphismDistance μ ν := by
  unfold homeomorphismDistance
  refine le_iInf fun h => le_iInf fun hh => ?_
  rw [← antipodal_dist, ← must_move_a h hh.2]
  exact le_iSup (fun x => edist (h x) x) a

private theorem short_ba : edist b a ≤ ENNReal.ofReal (3 / 2) := by
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖Complex.I - 1‖ ≤ 3 / 2
  have he : ‖Complex.I - 1‖ ^ 2 = 2 := by
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply]
  nlinarith [norm_nonneg (Complex.I - 1)]

private theorem short_cb : edist c b ≤ ENNReal.ofReal (3 / 2) := by
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖(-1 : ℂ) - Complex.I‖ ≤ 3 / 2
  have he : ‖(-1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply]
  nlinarith [norm_nonneg ((-1 : ℂ) - Complex.I)]

set_option maxHeartbeats 1000000 in
private theorem upper_bound : wassersteinInfinity μ ν ≤ ENNReal.ofReal (3 / 2) := by
  letI : MeasurableSpace (UnitCircle × UnitCircle) := borel (UnitCircle × UnitCircle)
  letI : BorelSpace (UnitCircle × UnitCircle) := ⟨rfl⟩
  let π : Measure (UnitCircle × UnitCircle) :=
    atom 1 (a, a) + atom 2 (b, a) + atom 2 (b, b) + atom 2 (c, b) + atom 1 (c, c)
  have hf : Measurable (Prod.fst : UnitCircle × UnitCircle → UnitCircle) :=
    continuous_fst.measurable
  have hs : Measurable (Prod.snd : UnitCircle × UnitCircle → UnitCircle) :=
    continuous_snd.measurable
  have hfst : π.map Prod.fst = μ := by
    simp only [π, Measure.map_add _ _ hf, atom_map hf]
    calc
      _ = atom 1 a + (atom 2 b + atom 2 b) + (atom 2 c + atom 1 c) := by ac_rfl
      _ = μ := by rw [atom_add, atom_add] <;> rfl
  have hsnd : π.map Prod.snd = ν := by
    simp only [π, Measure.map_add _ _ hs, atom_map hs]
    calc
      _ = atom 1 c + (atom 2 b + atom 2 b) + (atom 1 a + atom 2 a) := by ac_rfl
      _ = ν := by rw [atom_add, atom_add] <;> rfl
  unfold wassersteinInfinity
  refine iInf_le_of_le π (iInf_le_of_le ⟨hfst, hsnd⟩ ?_)
  refine essSup_le_of_ae_le _ ?_ (by isBoundedDefault)
  let bound : UnitCircle × UnitCircle → Prop :=
    fun p => edist p.1 p.2 ≤ ENNReal.ofReal (3 / 2)
  have haa := atom_ae (P := bound) (x := (a, a)) 1 (by simp [bound])
  have hba := atom_ae (P := bound) (x := (b, a)) 2 short_ba
  have hbb := atom_ae (P := bound) (x := (b, b)) 2 (by simp [bound])
  have hcb := atom_ae (P := bound) (x := (c, b)) 2 short_cb
  have hcc := atom_ae (P := bound) (x := (c, c)) 1 (by simp [bound])
  change ∀ᵐ p ∂π, bound p
  simp only [π, ae_add_measure_iff]
  exact ⟨⟨⟨⟨haa, hba⟩, hbb⟩, hcb⟩, hcc⟩

theorem strict_circle :
    ∃ γ μ ν : Measure UnitCircle, IsProbabilityMeasure γ ∧ inOrbit γ μ ∧ inOrbit γ ν ∧
      μ ≪ ν ∧ ν ≪ μ ∧ wassersteinInfinity μ ν < homeomorphismDistance μ ν := by
  refine ⟨μ, μ, ν, μ_prob, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨Homeomorph.refl _, ⟨∅, isCompact_empty, fun _ _ => rfl⟩, Measure.map_id⟩
  · exact ⟨reflection, ⟨Set.univ, isCompact_univ, fun x hx => (hx (Set.mem_univ x)).elim⟩,
      μ_map_reflection⟩
  · exact fun s => (same_nulls s).mpr
  · exact fun s => (same_nulls s).mp
  · calc
      wassersteinInfinity μ ν ≤ ENNReal.ofReal (3 / 2) := upper_bound
      _ < ENNReal.ofReal 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
      _ ≤ homeomorphismDistance μ ν := lower_bound

end OMA.P_mo_495234

theorem OMA.solution : type_of% @OMA.S_mo_495234.main := by
  refine ⟨?_, OMA.P_mo_495234.strict_circle⟩
  intro X _ _ _ γ μ ν _ _ _
  exact OMA.P_mo_495234.coupling_bound μ ν
