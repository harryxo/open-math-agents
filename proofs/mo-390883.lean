import OMAStatements.S_mo_390883
import Mathlib

namespace OMA.P_mo_390883

open MeasureTheory Set
open scoped NNReal
open OMA.S_mo_390883

private theorem measurable_of_intervals {Ω : Type*} [MeasurableSpace Ω]
    (α : ℝ≥0 → Ω → ℝ)
    (h : ∀ n : ℕ, Measurable fun p : Iic (n : ℝ≥0) × Ω => α p.1 p.2) :
    Measurable fun p : ℝ≥0 × Ω => α p.1 p.2 := by
  intro s hs
  let D (n : ℕ) : Set (ℝ≥0 × Ω) := {p | p.1 ≤ (n : ℝ≥0)}
  have hD (n : ℕ) : MeasurableSet (D n) := by
    change MeasurableSet (Prod.fst ⁻¹' Iic (n : ℝ≥0))
    exact measurable_fst measurableSet_Iic
  have hr (n : ℕ) : Measurable fun p : D n => α p.1.1 p.1.2 := by
    let f (p : D n) : Iic (n : ℝ≥0) × Ω := (⟨p.1.1, p.2⟩, p.1.2)
    have hf : Measurable f :=
      ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    exact (h n).comp hf
  have hcover : (fun p : ℝ≥0 × Ω => α p.1 p.2) ⁻¹' s =
      ⋃ n : ℕ, Subtype.val '' ((fun p : D n => α p.1.1 p.1.2) ⁻¹' s) := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := exists_nat_ge p.1
      exact mem_iUnion.mpr ⟨n, ⟨⟨p, hn⟩, hp, rfl⟩⟩
    · intro hp
      obtain ⟨n, q, hq, rfl⟩ := mem_iUnion.mp hp
      exact hq
  rw [hcover]
  exact MeasurableSet.iUnion fun n => (hD n).subtype_image (hr n hs)

private theorem full_representation {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → Path) (α : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, Measurable fun ω => X ω t)
    (hα : IsProgressive (Filtration.natural (fun t ω => X ω t)
      (fun t => (hX t).stronglyMeasurable)) α) :
    ∃ f : ℝ≥0 × Path → ℝ, PathMeasurable f ∧ ∀ t ω, α t ω = f (t, X ω) := by
  letI : MeasurableSpace Path := borel Path
  letI : BorelSpace Path := ⟨rfl⟩
  let mX : MeasurableSpace Ω := (borel Path).comap X
  have hn (t : ℝ≥0) :
      Filtration.natural (fun t ω => X ω t) (fun t => (hX t).stronglyMeasurable) t ≤ mX := by
    change (⨆ j ≤ t, (inferInstance : MeasurableSpace ℝ).comap (fun ω => X ω j)) ≤ mX
    refine iSup₂_le fun j _ => ?_
    have heval : Measurable fun p : Path => p j := (continuous_eval_const j).measurable
    exact MeasurableSpace.comap_le_comap_of_eq_comp (fun p : Path => p j) heval rfl
  have hm : Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod mX]
      fun p : ℝ≥0 × Ω => α p.1 p.2 := by
    apply @measurable_of_intervals Ω mX α
    intro n
    apply (hα n).mono _ le_rfl
    exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (hn n))
  let Z : ℝ≥0 × Ω → ℝ≥0 × Path := Prod.map id X
  have hprod : (inferInstance : MeasurableSpace (ℝ≥0 × Path)).comap Z =
      (inferInstance : MeasurableSpace ℝ≥0).prod mX := by
    change ((inferInstance : MeasurableSpace ℝ≥0).prod (borel Path)).comap (Prod.map id X) = _
    rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id]
  have hZ : Measurable[(inferInstance : MeasurableSpace (ℝ≥0 × Path)).comap Z]
      fun p : ℝ≥0 × Ω => α p.1 p.2 := by
    rw [hprod]
    exact hm
  obtain ⟨f, hf, heq⟩ := hZ.exists_eq_measurable_comp
  exact ⟨f, hf, fun t ω => congr_fun heq (t, ω)⟩

end OMA.P_mo_390883

theorem OMA.solution : type_of% @OMA.S_mo_390883.main := by
  intro Ω _ P _ X α hX hα
  exact Or.inl (OMA.P_mo_390883.full_representation X α hX hα)
