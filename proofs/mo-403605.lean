import OMAStatements.S_mo_403605
import Mathlib

open Set Topology

namespace OMA.P_mo_403605

open OMA.S_mo_403605

private theorem lindelof_compact_prod (Y B : Type) [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace B] [LindelofSpace B] : LindelofSpace (Y × B) := by
  classical
  constructor
  apply isLindelof_of_countable_subcover
  intro ι U hU hcover
  have hslice (b : B) : IsCompact (range fun y : Y => (y, b)) :=
    isCompact_range (continuous_id.prodMk continuous_const)
  choose T hT using fun b => (hslice b).elim_finite_subcover U hU
    (fun p _ => hcover (mem_univ p))
  let V (b : B) : Set B := (Prod.snd '' (⋃ i ∈ T b, U i)ᶜ)ᶜ
  have hV (b : B) : IsOpen (V b) :=
    (isClosedMap_snd_of_compactSpace _ (isOpen_biUnion fun i _ => hU i).isClosed_compl).isOpen_compl
  have hb (b : B) : b ∈ V b := by
    rintro ⟨⟨y, b'⟩, hp, rfl⟩
    exact hp (hT b' (mem_range_self y))
  obtain ⟨S, hS, hcoverS⟩ := isLindelof_univ.elim_countable_subcover V hV
    (fun b _ => mem_iUnion.mpr ⟨b, hb b⟩)
  refine ⟨⋃ b ∈ S, (↑(T b) : Set ι), hS.biUnion (fun b _ => (T b).finite_toSet.countable), ?_⟩
  intro p _
  obtain ⟨b, hb', hp⟩ := mem_iUnion₂.mp (hcoverS (mem_univ p.2))
  have hp' : p ∈ ⋃ i ∈ T b, U i := by
    by_contra hmiss
    exact hp ⟨p, hmiss, rfl⟩
  obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp hp'
  exact mem_iUnion₂.mpr ⟨i, mem_iUnion₂.mpr ⟨b, hb', hi⟩, hpi⟩

/- Each point of the F-sigma-delta set can be paired with a sequence of
   indices witnessing membership in the closed sets. -/
private theorem fsigmadelta_lindelof {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {A : Set Y} (hA : IsFSigmaDelta A) : IsLindelof A := by
  classical
  obtain ⟨F, hF, hA⟩ := hA
  let D (n : ℕ) : Set (Y × (ℕ → ℕ)) := {p | p.1 ∈ F n (p.2 n)}
  have hclosed (n : ℕ) : IsClosed (D n) := by
    have hcompl : (D n)ᶜ = ⋃ m : ℕ, (F n m)ᶜ ×ˢ {b : ℕ → ℕ | b n = m} := by
      ext p
      simp only [D, mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_prod]
      constructor
      · exact fun h => ⟨p.2 n, h, rfl⟩
      · rintro ⟨m, h, e⟩
        simpa only [e] using h
    rw [← isOpen_compl_iff, hcompl]
    refine isOpen_iUnion fun m => (hF n m).isOpen_compl.prod ?_
    change IsOpen ((fun b : ℕ → ℕ => b n) ⁻¹' ({m} : Set ℕ))
    exact (isOpen_discrete _).preimage (continuous_apply n)
  letI : LindelofSpace (Y × (ℕ → ℕ)) := lindelof_compact_prod Y (ℕ → ℕ)
  have h := (isClosed_iInter hclosed).isLindelof.image continuous_fst
  have himage : Prod.fst '' (⋂ n, D n) = A := by
    rw [hA]
    ext x
    constructor
    · rintro ⟨⟨y, b⟩, hb, rfl⟩
      exact mem_iInter.mpr fun n => mem_iUnion.mpr ⟨b n, mem_iInter.mp hb n⟩
    · intro hx
      have hm (n : ℕ) : ∃ m, x ∈ F n m := mem_iUnion.mp (mem_iInter.mp hx n)
      choose b hb using hm
      exact ⟨(x, b), mem_iInter.mpr hb, rfl⟩
  exact himage ▸ h

private theorem kanalytic_lindelof {X : Type} [TopologicalSpace X] (h : IsKAnalytic X) :
    LindelofSpace X := by
  obtain ⟨Z, tZ, ⟨Y, tY, hY, A, hA, ⟨e⟩⟩, f, hf, hs⟩ := h
  letI := tZ
  letI := tY
  letI := hY
  have hA' : IsLindelof (univ : Set A) :=
    isLindelof_iff_isLindelof_univ.mp (fsigmadelta_lindelof hA)
  have hZ : IsLindelof (univ : Set Z) := by
    rw [← image_univ_of_surjective e.symm.surjective]
    exact hA'.image e.symm.continuous
  exact ⟨by rw [← image_univ_of_surjective hs]; exact hZ.image hf⟩

theorem compactification_counterexample
    (h : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
      [SigmaCompactSpace X] (A : Set X), IsOpen A → IsKAnalytic A) : False := by
  letI : TopologicalSpace ℝ := ⊥
  letI : DiscreteTopology ℝ := ⟨rfl⟩
  let A : Set (OnePoint ℝ) := range ((↑) : ℝ → OnePoint ℝ)
  have hA : LindelofSpace A :=
    kanalytic_lindelof (h (OnePoint ℝ) A OnePoint.isOpen_range_coe)
  have hset := isLindelof_iff_lindelofSpace.mpr hA
  have hR : IsLindelof (univ : Set ℝ) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.isLindelof_iff.mpr
      (by simpa only [image_univ, A] using hset)
  exact Cardinal.not_countable_real hR.countable_of_discrete

end OMA.P_mo_403605

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403605.main) := by
  exact OMA.P_mo_403605.compactification_counterexample
