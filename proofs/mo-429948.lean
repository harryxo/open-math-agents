import OMAStatements.S_mo_429948
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_429948.main := by
  intro q hq G
  have hGd : IsGδ G := IsGδ.iInter_of_isOpen (fun n => isOpen_iUnion (fun i => isOpen_Ioo))
  have hrad : ∀ i n : ℕ, (0:ℝ) < 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)) := by
    intro i n; positivity
  have hQ : ∀ r : ℚ, (r : ℝ) ∈ G := by
    intro r
    obtain ⟨i, rfl⟩ := hq r
    simp only [G, Set.mem_iInter, Set.mem_iUnion]
    intro n
    refine ⟨i, ?_, ?_⟩ <;> linarith [hrad i n]
  have hvol : ∀ n : ℕ, volume G ≤ ENNReal.ofReal (1 / ((n:ℝ) + 1)) := by
    intro n
    calc volume G ≤ volume (⋃ i : ℕ, Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
        ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))) := measure_mono (Set.iInter_subset _ n)
      _ ≤ ∑' i : ℕ, volume (Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
        ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))) := measure_iUnion_le _
      _ = ∑' i : ℕ, ENNReal.ofReal (1 / ((n:ℝ) + 1) / 2 / 2 ^ i) := by
        congr 1; ext i
        rw [Real.volume_Ioo]
        congr 1
        field_simp
        ring
      _ = ENNReal.ofReal (∑' i : ℕ, 1 / ((n:ℝ) + 1) / 2 / 2 ^ i) := by
        rw [ENNReal.ofReal_tsum_of_nonneg]
        · intro i; positivity
        · exact (summable_geometric_two' _)
      _ = ENNReal.ofReal (1 / ((n:ℝ) + 1)) := by rw [tsum_geometric_two']
  have hv : volume G = 0 := by
    apply nonpos_iff_eq_zero.mp
    have ht : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n:ℝ) + 1))) Filter.atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto' ht hvol
  refine ⟨hGd, hv, ?_⟩
  have hGdense : Dense G := by
    refine Rat.denseRange_cast.mono ?_
    rintro _ ⟨r, rfl⟩
    exact hQ r
  have h := Dense.inter_of_Gδ hGd IsGδ.setOfPred_irrational hGdense dense_irrational
  convert h using 1
  ext x
  simp [Irrational]
