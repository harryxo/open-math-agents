import OMAStatements.S_mo_228786
import Mathlib

open Filter
open scoped Topology

namespace OMA.P_mo_228786

open OMA.S_mo_228786
open BoundedContinuousFunction

theorem exists_sequence_lub (s : Set Seq) (hs : s.Nonempty) (hb : BddAbove s) :
    ∃ a, IsLUB s a := by
  obtain ⟨f, hf⟩ := hs
  obtain ⟨b, hb⟩ := hb
  let values (n : ℕ) := (fun x : Seq => x n) '' s
  let supValue (n : ℕ) := sSup (values n)
  have values_nonempty (n : ℕ) : (values n).Nonempty := ⟨f n, f, hf, rfl⟩
  have values_upper (n : ℕ) : b n ∈ upperBounds (values n) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hb hx n
  have le_supValue {x : Seq} (hx : x ∈ s) (n : ℕ) : x n ≤ supValue n :=
    le_csSup ⟨b n, values_upper n⟩ ⟨x, hx, rfl⟩
  have supValue_le (n : ℕ) : supValue n ≤ b n :=
    csSup_le (values_nonempty n) (values_upper n)
  have bounded (n : ℕ) : ‖supValue n‖ ≤ max ‖f‖ ‖b‖ := by
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h : -‖f‖ ≤ f n := (abs_le.mp (by
        simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm n)).1
      exact (neg_le_neg (le_max_left _ _)).trans (h.trans (le_supValue hf n))
    · have h : b n ≤ ‖b‖ := (abs_le.mp (by
        simpa only [Real.norm_eq_abs] using b.norm_coe_le_norm n)).2
      exact (supValue_le n).trans (h.trans (le_max_right _ _))
  refine ⟨ofNormedAddCommGroupDiscrete supValue _ bounded, ?_, ?_⟩
  · intro x hx n
    exact le_supValue hx n
  · intro g hg n
    apply csSup_le (values_nonempty n)
    rintro _ ⟨x, hx, rfl⟩
    exact hg hx n

theorem tendsto_limit (U : Ultrafilter ℕ) (x : Seq) :
    Tendsto (fun n => x n) (U : Filter ℕ)
      (𝓝 ((U : Filter ℕ).limUnder (fun n => x n))) := by
  apply tendsto_nhds_limUnder
  have hc : IsCompact (Metric.closedBall (0 : ℝ) ‖x‖) := isCompact_closedBall _ _
  obtain ⟨r, _, hr⟩ := hc.ultrafilter_le_nhds (U.map (fun n => x n)) (by
    rw [le_principal_iff]
    change ∀ᶠ n in (U : Filter ℕ), x n ∈ Metric.closedBall (0 : ℝ) ‖x‖
    exact Eventually.of_forall (fun n => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact x.norm_coe_le_norm n))
  exact ⟨r, hr⟩

noncomputable def limit (U : Ultrafilter ℕ) : Seq →ₗ[ℝ] ℝ where
  toFun x := (U : Filter ℕ).limUnder (fun n => x n)
  map_add' x y := tendsto_nhds_unique (tendsto_limit U (x + y))
    ((tendsto_limit U x).add (tendsto_limit U y))
  map_smul' r x := tendsto_nhds_unique (tendsto_limit U (r • x))
    (tendsto_const_nhds.mul (tendsto_limit U x))

theorem limit_const (U : Ultrafilter ℕ) (r : ℝ) :
    limit U (const ℕ r) = r :=
  tendsto_nhds_unique (tendsto_limit U (const ℕ r)) tendsto_const_nhds

theorem limit_mono (U : Ultrafilter ℕ) : Monotone (limit U) := by
  intro x y h
  exact le_of_tendsto_of_tendsto' (tendsto_limit U x) (tendsto_limit U y) h

theorem limit_sup (U : Ultrafilter ℕ) (x y : Seq) :
    limit U (x ⊔ y) = max (limit U x) (limit U y) :=
  tendsto_nhds_unique (tendsto_limit U (x ⊔ y))
    ((tendsto_limit U x).max (tendsto_limit U y))

theorem limit_abs (U : Ultrafilter ℕ) (x : Seq) :
    limit U |x| = |limit U x| := by
  change limit U (x ⊔ -x) = max (limit U x) (-limit U x)
  rw [limit_sup, map_neg]

noncomputable def spike (j : ℕ) : Seq :=
  ofNormedAddCommGroupDiscrete (fun n => if n = j then 1 else 0) 1 (by
    intro n
    split_ifs <;> norm_num)

theorem spike_apply (j n : ℕ) : spike j n = if n = j then 1 else 0 := rfl

theorem limit_spike (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (j : ℕ) :
    limit U (spike j) = 0 := by
  have ev : ∀ᶠ n in (U : Filter ℕ), (0 : ℝ) = spike j n :=
    hU <| (eventually_gt_atTop j).mono (fun n hn => by
      simp [spike_apply, ne_of_gt hn])
  exact tendsto_nhds_unique (tendsto_limit U (spike j))
    (tendsto_const_nhds.congr' ev)

theorem spike_isLUB : IsLUB (Set.range spike) (const ℕ (1 : ℝ)) := by
  constructor
  · rintro _ ⟨j, rfl⟩ n
    change spike j n ≤ 1
    rw [spike_apply]
    split_ifs <;> norm_num
  · intro f hf n
    have h : spike n n ≤ f n := hf (Set.mem_range_self n) n
    simpa [spike_apply] using h

end OMA.P_mo_228786

open OMA.S_mo_228786 OMA.P_mo_228786

theorem OMA.solution : type_of% @OMA.S_mo_228786.main := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let L := limit U
  have hsurj : Function.Surjective L :=
    fun r => ⟨BoundedContinuousFunction.const ℕ r, limit_const U r⟩
  refine ⟨exists_sequence_lub, U, hU, L, tendsto_limit U, ?_, ?_,
    L.quotKerEquivOfSurjective hsurj, ?_⟩
  · intro x y h hy
    change L x = 0
    have hxy := limit_mono U h
    change limit U |x| ≤ limit U |y| at hxy
    change limit U y = 0 at hy
    rw [limit_abs, limit_abs, hy, abs_zero] at hxy
    exact abs_eq_zero.mp (le_antisymm hxy (abs_nonneg _))
  · refine ⟨Set.range spike, ⟨spike 0, Set.mem_range_self 0⟩, ?_,
      BoundedContinuousFunction.const ℕ 1, spike_isLUB, ?_⟩
    · rintro _ ⟨j, rfl⟩
      refine ⟨?_, limit_spike U hU j⟩
      intro n
      change 0 ≤ spike j n
      rw [spike_apply]
      split_ifs <;> norm_num
    · change ¬ limit U (BoundedContinuousFunction.const ℕ 1) = 0
      rw [limit_const]
      exact one_ne_zero
  · intro x y
    change L.quotKerEquivOfSurjective hsurj (Submodule.Quotient.mk x) ≤
      L.quotKerEquivOfSurjective hsurj (Submodule.Quotient.mk y) ↔
        ∃ k ∈ LinearMap.ker L, x ≤ y + k
    rw [LinearMap.quotKerEquivOfSurjective_apply_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    constructor
    · intro h
      refine ⟨(x - y) ⊔ 0, ?_, ?_⟩
      · change limit U ((x - y) ⊔ 0) = 0
        rw [limit_sup, map_sub, map_zero, max_eq_right (sub_nonpos.mpr h)]
      · have hk : x - y ≤ (x - y) ⊔ 0 := le_sup_left
        exact (sub_le_iff_le_add'.mp hk)
    · rintro ⟨k, hk, h⟩
      change L k = 0 at hk
      have hm : L x ≤ L (y + k) := limit_mono U h
      simpa only [map_add, hk, add_zero] using hm
