import OMAStatements.S_mo_168954
import Mathlib

namespace OMA.P_mo_168954

open Set Metric

private abbrev Plane := ℝ × ℝ

/- The open sectors meet the strict epigraph only near the origin, with the
   size of the overlap tending to zero. Adjoining the origin gives connected
   metric-ball neighborhoods there. -/
private def hub : Set Plane := {z | z.1 ^ 2 < z.2}

private noncomputable def slope (n : ℕ) : ℝ := 1 / (n + 1)

private def sector (n : ℕ) : Set Plane :=
  {z | 0 < z.1 ∧ slope (n + 1) * z.1 < z.2 ∧ z.2 < slope n * z.1}

private def region : Set Plane := hub ∪ ⋃ n, sector n

private def space : Set Plane := insert 0 region

private theorem hub_open : IsOpen hub :=
  isOpen_lt (continuous_fst.pow 2) continuous_snd

private theorem sector_open (n : ℕ) : IsOpen (sector n) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt (continuous_const.mul continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_const.mul continuous_fst)))

private theorem region_open : IsOpen region := hub_open.union (isOpen_iUnion sector_open)

private theorem hub_convex : Convex ℝ hub := by
  have h : ConvexOn ℝ (univ : Set ℝ) (fun x : ℝ => x ^ 2) :=
    (by decide : Even (2 : ℕ)).convexOn_pow
  simpa [hub] using h.convex_strict_epigraph

private theorem sector_convex (n : ℕ) : Convex ℝ (sector n) := by
  refine convex_iff_forall_pos.mpr ?_
  intro x hx y hy a b ha hb _
  rcases hx with ⟨hx, hxl, hxu⟩
  rcases hy with ⟨hy, hyl, hyu⟩
  change 0 < a * x.1 + b * y.1 ∧
    slope (n + 1) * (a * x.1 + b * y.1) < a * x.2 + b * y.2 ∧
    a * x.2 + b * y.2 < slope n * (a * x.1 + b * y.1)
  refine ⟨by positivity, ?_, ?_⟩
  · calc
      _ = a * (slope (n + 1) * x.1) + b * (slope (n + 1) * y.1) := by ring
      _ < _ := add_lt_add (mul_lt_mul_of_pos_left hxl ha) (mul_lt_mul_of_pos_left hyl hb)
  · calc
      _ < a * (slope n * x.1) + b * (slope n * y.1) :=
        add_lt_add (mul_lt_mul_of_pos_left hxu ha) (mul_lt_mul_of_pos_left hyu hb)
      _ = _ := by ring

private theorem slope_pos (n : ℕ) : 0 < slope n := by
  unfold slope
  positivity

private theorem slope_antitone : Antitone slope := by
  intro i j hij
  apply one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ) + 1)
  exact add_le_add (by exact_mod_cast hij : (i : ℝ) ≤ (j : ℝ)) le_rfl

private theorem slope_step (n : ℕ) : slope (n + 1) < slope n := by
  apply one_div_lt_one_div_of_lt (by positivity : 0 < (n : ℝ) + 1)
  push_cast
  linarith

private theorem slope_le_one (n : ℕ) : slope n ≤ 1 := by
  simpa [slope] using slope_antitone (Nat.zero_le n)

private noncomputable def middle (n : ℕ) : ℝ := (slope n + slope (n + 1)) / 2

private theorem middle_pos (n : ℕ) : 0 < middle n := by
  unfold middle
  linarith [slope_pos n, slope_pos (n + 1)]

private theorem sector_point (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (t, middle n * t) ∈ sector n := by
  have hs := slope_step n
  refine ⟨ht, mul_lt_mul_of_pos_right ?_ ht, mul_lt_mul_of_pos_right ?_ ht⟩ <;>
    unfold middle <;> linarith

private theorem sector_meets_hub (n : ℕ) : (hub ∩ sector n).Nonempty := by
  let t := middle n / 2
  have ht : 0 < t := half_pos (middle_pos n)
  refine ⟨(t, middle n * t), ?_, sector_point n ht⟩
  change t ^ 2 < middle n * t
  have htm : t < middle n := by dsimp [t]; linarith [middle_pos n]
  simpa [pow_two] using mul_lt_mul_of_pos_right htm ht

private theorem region_connected : IsConnected region := by
  let q : Plane := (0, 1)
  have hq : q ∈ hub := by norm_num [q, hub]
  refine ⟨⟨q, Or.inl hq⟩, isPreconnected_of_forall q ?_⟩
  intro z hz
  rcases hz with hz | hz
  · exact ⟨hub, subset_union_left, hq, hz, hub_convex.isPreconnected⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    refine ⟨hub ∪ sector n, union_subset_union_right hub (subset_iUnion sector n),
      Or.inl hq, Or.inr hn, ?_⟩
    exact hub_convex.isPreconnected.union' (sector_meets_hub n) (sector_convex n).isPreconnected

private theorem space_star : StarConvex ℝ (0 : Plane) space := by
  intro z hz a b ha hb hab
  simp only [smul_zero, zero_add]
  rcases hb.eq_or_lt with h | hb'
  · simp [← h, space]
  have hb1 : b ≤ 1 := by linarith
  rcases mem_insert_iff.mp hz with rfl | hz
  · simp [space]
  apply mem_insert_of_mem
  rcases hz with hh | hs
  · apply Or.inl
    change (b * z.1) ^ 2 < b * z.2
    change z.1 ^ 2 < z.2 at hh
    calc
      (b * z.1) ^ 2 = (b * b) * z.1 ^ 2 := by ring
      _ ≤ b * z.1 ^ 2 :=
        mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hb1 hb) (sq_nonneg _)
      _ < b * z.2 := mul_lt_mul_of_pos_left hh hb'
  · obtain ⟨n, hx, hl, hu⟩ := mem_iUnion.mp hs
    apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨n, mul_pos hb' hx, ?_, ?_⟩
    · change slope (n + 1) * (b * z.1) < b * z.2
      rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left hl hb'
    · change b * z.2 < slope n * (b * z.1)
      rw [mul_left_comm (slope n) b]
      exact mul_lt_mul_of_pos_left hu hb'

private theorem origin_not_region : (0 : Plane) ∉ region := by
  simp [region, hub, sector]

private theorem ball_punctured_connected (z : Plane) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball z r \ {z}) := by
  have hdim : 1 < Module.rank ℝ Plane := Module.one_lt_rank_of_one_lt_finrank (by
    norm_num [Plane, Module.finrank_prod])
  let f := OpenPartialHomeomorph.univBall z r
  have hsource : f.source = univ := OpenPartialHomeomorph.univBall_source z r
  have htarget : f.target = ball z r := OpenPartialHomeomorph.univBall_target z hr
  have hzero : f 0 = z := OpenPartialHomeomorph.univBall_apply_zero z r
  have hcont : Continuous f := OpenPartialHomeomorph.continuous_univBall z r
  have hinj : Function.Injective f := by
    intro a b hab
    exact f.injOn (by rw [hsource]; trivial) (by rw [hsource]; trivial) hab
  have himage : f '' (univ : Set Plane) = ball z r := by
    rw [← hsource, f.image_source_eq_target, htarget]
  have heq : f '' (({0} : Set Plane)ᶜ) = ball z r \ {z} := by
    rw [compl_eq_univ_sdiff, Set.image_sdiff hinj, himage, image_singleton, hzero]
  rw [← heq]
  exact (isConnected_compl_singleton_of_one_lt_rank hdim 0).image f hcont.continuousOn

private theorem connected_diff_point {s : Set Plane} (hs : IsConnected s) (z : Plane)
    {r : ℝ} (hr : 0 < r) (hbs : ball z r ⊆ s) : IsConnected (s \ {z}) := by
  let P := ball z r \ ({z} : Set Plane)
  have hP : IsConnected P := ball_punctured_connected z hr
  have hsub : P ⊆ s \ {z} := sdiff_subset_sdiff_left hbs
  refine ⟨hP.nonempty.mono hsub, ?_⟩
  intro u v hu hv hcov hsu hsv
  by_contra hsep
  have finish (u v : Set Plane) (hu : IsOpen u) (hv : IsOpen v)
      (hcov : s \ {z} ⊆ u ∪ v) (hsu : ((s \ {z}) ∩ u).Nonempty)
      (hsv : ((s \ {z}) ∩ v).Nonempty) (hsep : ¬ ((s \ {z}) ∩ (u ∩ v)).Nonempty)
      (hPu : (P ∩ u).Nonempty) : False := by
    have hPv : ¬ (P ∩ v).Nonempty := by
      intro hv'
      obtain ⟨w, hw, huv⟩ := hP.isPreconnected u v hu hv (hsub.trans hcov) hPu hv'
      exact hsep ⟨w, hsub hw, huv⟩
    have hcov' : s ⊆ (u ∪ ball z r) ∪ (v \ {z}) := by
      intro w hw
      by_cases hwz : w = z
      · exact Or.inl (Or.inr (hwz ▸ mem_ball_self hr))
      · have hw' : w ∈ s \ {z} := ⟨hw, hwz⟩
        rcases hcov hw' with hwu | hwv
        · exact Or.inl (Or.inl hwu)
        · exact Or.inr ⟨hwv, hwz⟩
    obtain ⟨w, hw, hwu | hwb, hwv, hwz⟩ := hs.isPreconnected _ _ (hu.union isOpen_ball)
      (hv.sdiff isClosed_singleton) hcov'
      (hsu.mono (fun _ h => ⟨h.1.1, Or.inl h.2⟩))
      (hsv.mono (fun _ h => ⟨h.1.1, h.2, h.1.2⟩))
    · exact hsep ⟨w, ⟨hw, hwz⟩, hwu, hwv⟩
    · exact hPv ⟨w, ⟨hwb, hwz⟩, hwv⟩
  obtain ⟨w, hw⟩ := hP.nonempty
  rcases hcov (hsub hw) with hwu | hwv
  · exact finish u v hu hv hcov hsu hsv hsep ⟨w, hw, hwu⟩
  · exact finish v u hv hu (by simpa [union_comm] using hcov) hsv hsu
      (by simpa [inter_comm u v] using hsep) ⟨w, hw, hwv⟩

private def origin : space := ⟨0, mem_insert _ _⟩

private theorem space_connected : IsConnected space :=
  (space_star.isPathConnected origin.property).isConnected

private theorem connected_preimage {s : Set Plane} (hs : IsConnected s) (hsub : s ⊆ space) :
    IsConnected ((Subtype.val : space → Plane) ⁻¹' s) := by
  have heq : (Subtype.val : space → Plane) '' ((Subtype.val : space → Plane) ⁻¹' s) = s := by
    rw [Subtype.image_preimage_val, inter_eq_right.mpr hsub]
  refine ⟨?_, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
  · obtain ⟨z, hz⟩ := hs.nonempty
    exact ⟨⟨z, hsub hz⟩, hz⟩
  · rw [heq]
    exact hs.isPreconnected

private theorem no_cut (z : space) : IsConnected ({z}ᶜ : Set space) := by
  have hpre : IsConnected (space \ {z.val}) := by
    by_cases hz : z.val = 0
    · rw [hz]
      have heq : space \ ({0} : Set Plane) = region := by
        simp [space, origin_not_region]
      rw [heq]
      exact region_connected
    · have hreg : z.val ∈ region := (mem_insert_iff.mp z.property).resolve_left hz
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp region_open z.val hreg
      exact connected_diff_point space_connected z.val hr
        (hball.trans fun _ h => mem_insert_of_mem _ h)
  have hs := connected_preimage hpre (fun _ h => h.1)
  convert hs using 1
  ext w
  simp only [mem_compl_iff, mem_singleton_iff, mem_preimage, mem_sdiff, w.property, true_and]
  exact not_congr Subtype.val_inj.symm

private theorem space_locally_connected : LocallyConnectedSpace space := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro z U hU
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp hU
  by_cases hz : z.val = 0
  · have heq : (Subtype.val : space → Plane) ⁻¹' (space ∩ ball 0 r) = ball z r := by
      ext w
      simp [Metric.mem_ball, ← hz, Subtype.dist_eq]
    have hstar : StarConvex ℝ (0 : Plane) (space ∩ ball 0 r) :=
      space_star.inter ((convex_ball 0 r).starConvex (mem_ball_self hr))
    have hc := connected_preimage
      (hstar.isPathConnected ⟨origin.property, mem_ball_self hr⟩).isConnected inter_subset_left
    rw [heq] at hc
    exact ⟨ball z r, hru, isOpen_ball, mem_ball_self hr, hc⟩
  · have hreg : z.val ∈ region := (mem_insert_iff.mp z.property).resolve_left hz
    obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.mp region_open z.val hreg
    let t := min r s
    have ht : 0 < t := lt_min hr hs
    have hsub : ball z.val t ⊆ space :=
      (ball_subset_ball (min_le_right r s)).trans (hball.trans fun _ h => mem_insert_of_mem _ h)
    have hc := connected_preimage ((convex_ball z.val t).isConnected ⟨z.val, mem_ball_self ht⟩) hsub
    exact ⟨ball z t, (ball_subset_ball (min_le_left r s)).trans hru, isOpen_ball,
      mem_ball_self ht, hc⟩

private theorem space_infinite : Infinite space := by
  let f (n : ℕ) : space := ⟨(0, (n : ℝ) + 1), mem_insert_of_mem _ (Or.inl (by
    change (0 : ℝ) ^ 2 < (n : ℝ) + 1
    norm_num
    positivity))⟩
  refine Infinite.of_injective f ?_
  intro i j hij
  have heq := congrArg (fun z : space => z.val.2) hij
  change (i : ℝ) + 1 = (j : ℝ) + 1 at heq
  exact_mod_cast (add_right_cancel heq)

private theorem sector_disjoint {m n : ℕ} (hmn : m ≠ n) : Disjoint (sector m) (sector n) := by
  have aux {i j : ℕ} (hij : i < j) : Disjoint (sector i) (sector j) := by
    apply disjoint_left.mpr
    rintro z ⟨hz, hl, _⟩ ⟨_, _, hu⟩
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (slope_antitone hij) hz.le)) (hl.trans hu)
  rcases lt_or_gt_of_ne hmn with h | h
  · exact aux h
  · exact (aux h).symm

private theorem sector_overlap_small (n : ℕ) : hub ∩ sector n ⊆ ball 0 (slope n) := by
  rintro z ⟨hh, hx, hl, hu⟩
  change z.1 ^ 2 < z.2 at hh
  have ha := slope_pos n
  have hxa : z.1 < slope n := by
    apply lt_of_not_ge
    intro h
    exact (not_lt_of_ge (by simpa [pow_two] using mul_le_mul_of_nonneg_right h hx.le)) (hh.trans hu)
  have hy : 0 < z.2 := lt_of_le_of_lt (sq_nonneg _) hh
  have hya : z.2 < slope n :=
    hu.trans_le (by simpa using mul_le_mul_of_nonneg_left (hxa.le.trans (slope_le_one n)) ha.le)
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  change dist z.1 0 < slope n ∧ dist z.2 0 < slope n
  simpa only [Real.dist_eq, sub_zero, abs_of_pos hx, abs_of_pos hy] using And.intro hxa hya

private def small : Set space := {z | z.val.1 < 1}

private theorem small_open : IsOpen small :=
  isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const

private theorem origin_mem_small : origin ∈ small := by norm_num [small, origin]

private theorem no_small_connected_complement {U : Set space} (hU : IsOpen U)
    (hp : origin ∈ U) (hsmall : U ⊆ small) : ¬ IsPreconnected Uᶜ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  let V : Set space := (Subtype.val : space → Plane) ⁻¹' sector n
  let W : Set space := (Subtype.val : space → Plane) ⁻¹' (hub ∪ ⋃ m : {m : ℕ // m ≠ n}, sector m)
  have hV : IsOpen V := (sector_open n).preimage continuous_subtype_val
  have hW : IsOpen W := (hub_open.union
    (isOpen_iUnion fun m : {m : ℕ // m ≠ n} => sector_open m.val)).preimage continuous_subtype_val
  have hcov : Uᶜ ⊆ V ∪ W := by
    intro z hnot
    have hz : z.val ≠ 0 := fun hz => hnot ((Subtype.ext hz : z = origin) ▸ hp)
    rcases (mem_insert_iff.mp z.property).resolve_left hz with hh | hs
    · exact Or.inr (Or.inl hh)
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hs
      by_cases hmn : m = n
      · subst m
        exact Or.inl hm
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨m, hmn⟩, hm⟩))
  let v : space := ⟨(1, middle n * 1), mem_insert_of_mem _
    (Or.inr (mem_iUnion.mpr ⟨n, sector_point n (by norm_num)⟩))⟩
  let w : space := ⟨(1, 2), mem_insert_of_mem _ (Or.inl (by norm_num [hub]))⟩
  have hv : (Uᶜ ∩ V).Nonempty := ⟨v, fun h => (lt_irrefl (1 : ℝ)) (hsmall h),
    sector_point n (by norm_num)⟩
  have hw : (Uᶜ ∩ W).Nonempty := ⟨w, fun h => (lt_irrefl (1 : ℝ)) (hsmall h),
    Or.inl (by norm_num [w, hub])⟩
  intro hc
  obtain ⟨z, hzU, hzV, hzW⟩ := hc V W hV hW hcov hv hw
  apply hzU
  rcases hzW with hhub | hother
  · apply hball
    exact ball_subset_ball hn.le (sector_overlap_small n ⟨hhub, hzV⟩)
  · obtain ⟨m, hm⟩ := mem_iUnion.mp hother
    exact (disjoint_left.mp (sector_disjoint m.property) hm hzV).elim

end OMA.P_mo_168954

open OMA.P_mo_168954 in
theorem OMA.solution : type_of% @OMA.S_mo_168954.main := by
  let _ : Infinite space := space_infinite
  let _ : ConnectedSpace space := isConnected_iff_connectedSpace.mp space_connected
  let _ : LocallyConnectedSpace space := space_locally_connected
  intro h
  obtain ⟨B, hB, hconnected⟩ := h space no_cut
  obtain ⟨U, hUB, hpU, hsmall⟩ := hB.exists_subset_of_mem_open origin_mem_small small_open
  exact no_small_connected_complement (hB.isOpen hUB) hpU hsmall (hconnected U hUB).2
