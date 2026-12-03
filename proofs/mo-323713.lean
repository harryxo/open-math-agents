import OMAStatements.S_mo_323713
import Mathlib

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace OMA.P_mo_323713

private abbrev I : Set ℝ := Icc 0 1

private abbrev Basis := {p : ℚ × ℚ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1}

private noncomputable def width (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n / 4

private theorem cantor_disconnected : IsTotallyDisconnected cantorSet := by
  let _ : TotallyDisconnectedSpace cantorSet :=
    cantorSetHomeomorphNatToBool.symm.totallyDisconnectedSpace
  exact totallyDisconnectedSpace_subtype_iff.mp inferInstance

private noncomputable def copy (a b : ℝ) : Set ℝ :=
  (fun x : ℝ => a + (b-a)*x) '' cantorSet

private theorem copy_subset {a b : ℝ} (h : a < b) : copy a b ⊆ Icc a b := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨h₀,h₁⟩ := cantorSet_subset_unitInterval hx
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h.le) h₀,
    mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr h₁)]

private theorem copy_closed (a b : ℝ) : IsClosed (copy a b) :=
  (isCompact_cantorSet.image (by fun_prop)).isClosed

private theorem copy_dense_compl {a b : ℝ} (h : a < b) : Dense (copy a b)ᶜ := by
  have htd : IsTotallyDisconnected (copy a b) := by
    let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ (b-a) (sub_ne_zero.mpr (ne_of_gt h))).trans
      (Homeomorph.addLeft a)
    exact e.isEmbedding.isTotallyDisconnected_image.mpr cantor_disconnected
  rw [← interior_eq_empty_iff_dense_compl]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hsub : Ioo (x-ε) (x+ε) ⊆ copy a b := by
    intro y hy
    apply interior_subset (hb ?_)
    simpa [Real.dist_eq, abs_lt] using (show -(ε) < y-x ∧ y-x < ε from
      ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hc := htd _ hsub isPreconnected_Ioo
  have he := hc (show x ∈ Ioo (x-ε) (x+ε) by constructor <;> linarith)
    (show x+ε/2 ∈ Ioo (x-ε) (x+ε) by constructor <;> linarith)
  linarith

private structure Slot (p : Basis) (n : ℕ) where
  left : ℝ
  right : ℝ
  lower : (p.val.1 : ℝ) < left
  lt : left < right
  upper : right < (p.val.2 : ℝ)
  small : right - left ≤ width n

private theorem slot_avoid (q : ℕ → Basis) (n : ℕ) (prev : ∀ m < n, Slot (q m) m) :
    ∃ s : Slot (q n) n, ∀ (m : ℕ) (hm : m < n),
      Disjoint (copy s.left s.right) (copy (prev m hm).left (prev m hm).right) := by
  let D : Fin n → Set ℝ := fun i => (copy (prev i i.isLt).left (prev i i.isLt).right)ᶜ
  have hd (i : Fin n) : Dense (D i) := copy_dense_compl (prev i i.isLt).lt
  have ho (i : Fin n) : IsOpen (D i) := (copy_closed _ _).isOpen_compl
  have hD : Dense (⋂ i, D i) := dense_iInter_of_isOpen_nat
    (f := fun m => if h : m < n then D ⟨m, h⟩ else univ)
    (fun m => by split <;> simp_all) (fun m => by split <;> simp_all) |>.mono (by
      intro x hx
      exact mem_iInter.mpr fun i => by simpa [i.isLt] using mem_iInter.mp hx i.val)
  have hO : IsOpen (⋂ i, D i) := isOpen_iInter_of_finite ho
  let V := Ioo ((q n).val.1 : ℝ) ((q n).val.2 : ℝ) ∩ ⋂ i, D i
  have hV : IsOpen V := isOpen_Ioo.inter hO
  have hlt : ((q n).val.1 : ℝ) < ((q n).val.2 : ℝ) := by exact_mod_cast (q n).property.2.1
  obtain ⟨x, hx⟩ := dense_iff_inter_open.mp hD _ isOpen_Ioo (nonempty_Ioo.mpr hlt)
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.mp hV x hx
  let t := min (e/2) (width n)
  have ht : 0 < t := lt_min (by linarith) (by unfold width; positivity)
  have hte : t < e := (min_le_left _ _).trans_lt (by linarith)
  have htw : t ≤ width n := min_le_right _ _
  have hmem : Icc x (x+t) ⊆ V := by
    intro y hy
    apply hb
    simp only [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    linarith [hy.2]
  have hx' := (hmem (show x ∈ Icc x (x+t) from ⟨le_rfl, by linarith⟩)).1
  have hy' := (hmem (show x+t ∈ Icc x (x+t) from ⟨by linarith, le_rfl⟩)).1
  refine ⟨⟨x, x+t, hx'.1, by linarith, hy'.2, by linarith⟩, ?_⟩
  intro m hm
  rw [Set.disjoint_left]
  intro y hy hy'
  exact (mem_iInter.mp ((hmem (copy_subset (by linarith) hy)).2) ⟨m,hm⟩) hy'

/-- Every rational open interval in the unit interval gets a disjoint Cantor copy.
The enclosing intervals have total length at most one half. -/
private noncomputable def slots (q : ℕ → Basis) (n : ℕ) : Slot (q n) n :=
  Nat.strongRec (motive := fun n => Slot (q n) n) (fun n prev => (slot_avoid q n prev).choose) n

private theorem slots_disjoint (q : ℕ → Basis) {m n : ℕ} (hm : m < n) :
    Disjoint (copy (slots q n).left (slots q n).right)
      (copy (slots q m).left (slots q m).right) := by
  conv_lhs => unfold slots; rw [Nat.strongRec_eq]
  exact (slot_avoid q n (fun m _ => slots q m)).choose_spec m hm

private theorem embed_cantor : ∃ g : I → cantorSet, Function.Injective g := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  refine ⟨fun x => cantorSetEquivNatToBool.symm (fun n => decide ((q n : ℝ) < (x : ℝ))), ?_⟩
  intro x y h
  apply Subtype.ext
  have he := cantorSetEquivNatToBool.symm.injective h
  apply le_antisymm
  · by_contra! hxy
    obtain ⟨r, hyr, hrx⟩ := exists_rat_btwn hxy
    obtain ⟨n, rfl⟩ := hq r
    have hh := congrFun he n
    simp [hrx, not_lt.mpr hyr.le] at hh
  · by_contra! hyx
    obtain ⟨r, hxr, hry⟩ := exists_rat_btwn hyx
    obtain ⟨n, rfl⟩ := hq r
    have hh := congrFun he n
    simp [hry, not_lt.mpr hxr.le] at hh

private noncomputable def place (q : ℕ → Basis) (g : I → cantorSet) (n : ℕ) (x : I) : I :=
  let s := slots q n
  let t := s.left + (s.right-s.left) * (g x : ℝ)
  have ht : t ∈ Icc s.left s.right := copy_subset s.lt ⟨g x, (g x).property, rfl⟩
  ⟨t, ⟨le_trans (by exact_mod_cast (q n).property.1) (s.lower.le.trans ht.1),
    le_trans (ht.2.trans s.upper.le) (by exact_mod_cast (q n).property.2.2)⟩⟩

private theorem place_mem (q : ℕ → Basis) (g : I → cantorSet) (n : ℕ) (x : I) :
    (place q g n x : ℝ) ∈ copy (slots q n).left (slots q n).right :=
  ⟨g x, (g x).property, rfl⟩

private theorem place_inj (q : ℕ → Basis) {g : I → cantorSet} (hg : Function.Injective g) :
    Function.Injective (fun p : ℕ × I => place q g p.1 p.2) := by
  rintro ⟨m,x⟩ ⟨n,y⟩ he
  have hval := congrArg Subtype.val he
  have h₁ := place_mem q g m x
  have h₂ := place_mem q g n y
  rw [hval] at h₁
  have hmn : m = n := by
    rcases lt_trichotomy m n with h | h | h
    · exact ((Set.disjoint_left.mp (slots_disjoint q h)) h₂ h₁).elim
    · exact h
    · exact ((Set.disjoint_left.mp (slots_disjoint q h)) h₁ h₂).elim
  subst n
  congr 1
  apply hg
  apply Subtype.ext
  change (slots q m).left + ((slots q m).right-(slots q m).left) * (g x : ℝ) =
    (slots q m).left + ((slots q m).right-(slots q m).left) * (g y : ℝ) at hval
  have hp : (slots q m).right - (slots q m).left ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (slots q m).lt)
  exact mul_left_cancel₀ hp (add_left_cancel hval)

open Function

private abbrev Places := ℕ → I → I

private noncomputable def core (p : Places) (t : I) (x : ℝ) : ℝ :=
  if hx : x ∈ I then extend (fun n => p n ⟨x,hx⟩) width 0 t else 0

open Classical in
/-- Unused indices contribute at a single point in the lower quarter. -/
private noncomputable def tail (p : Places) (t : I) (x : ℝ) : ℝ :=
  if t ∉ range (fun a : ℕ × I => p a.1 a.2) ∧ x = (t : ℝ)/4 then 1 else 0

private noncomputable def family (p : Places) (t : I) (x : ℝ) : ℝ :=
  core p t x + tail p t x

private theorem inj_column {p : Places}
    (hp : Injective (fun a : ℕ × I => p a.1 a.2)) (x : I) :
    Injective (fun n => p n x) := by
  intro m n h
  have hpair : (m,x) = (n,x) := hp h
  exact congrArg Prod.fst hpair

private theorem core_place {p : Places} (hp : Injective (fun a : ℕ × I => p a.1 a.2))
    (n : ℕ) (x : I) : core p (p n x) x = width n := by
  rw [core, dif_pos x.property]
  exact (inj_column hp x).extend_apply _ _ _

private theorem tail_place (p : Places) (n : ℕ) (x : I) (y : ℝ) :
    tail p (p n x) y = 0 := by simp [tail, show p n x ∈ range (fun a : ℕ × I => p a.1 a.2) from ⟨(n,x), rfl⟩]

private theorem core_zero {p : Places} {t : I} {x : ℝ}
    (ht : ∀ n (a : I), p n a = t → (a : ℝ) ≠ x) : core p t x = 0 := by
  unfold core
  split
  · exact extend_apply' _ _ _ (fun ⟨n, hn⟩ => ht n _ hn rfl)
  · rfl

private theorem family_single {p : Places} (hp : Injective (fun a : ℕ × I => p a.1 a.2))
    (t : I) : ∃ x ∈ I, 0 < family p t x ∧ ∀ y ∈ I, y ≠ x → family p t y = 0 := by
  by_cases ht : t ∈ range (fun a : ℕ × I => p a.1 a.2)
  · obtain ⟨⟨n,x⟩, rfl⟩ := ht
    refine ⟨x, x.property, ?_, fun y _ hy => ?_⟩
    · rw [family, core_place hp, tail_place, add_zero]
      unfold width
      positivity
    · rw [family, tail_place, core_zero, add_zero]
      intro m a ha he
      have hh : (m,a) = (n,x) := hp ha
      exact hy (he.symm.trans (congrArg (fun b : ℕ × I => (b.2 : ℝ)) hh))
  · have hc (x : ℝ) : core p t x = 0 := core_zero (fun n a hn => (ht ⟨(n,a),hn⟩).elim)
    refine ⟨(t : ℝ)/4, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩, ?_,
      fun y _ hy => ?_⟩ <;> simp [family, tail, *]

private theorem width_summable : Summable width := summable_geometric_two.div_const 4

private theorem family_summable {p : Places} (hp : Injective (fun a : ℕ × I => p a.1 a.2))
    (x : ℝ) (hx : x ∈ I) : Summable (fun t => family p t x) := by
  have hc : Summable (fun t => core p t x) := by
    simpa only [core, dif_pos hx] using
      (summable_extend_zero (inj_column hp ⟨x,hx⟩)).mpr width_summable
  have ht : Summable (fun t => tail p t x) := by
    apply summable_of_hasFiniteSupport
    apply Set.Subsingleton.finite
    intro t h₁ s h₂
    have ht₁ : x = (t : ℝ)/4 := by
      by_contra! hn
      exact h₁ (by simp [tail, hn])
    have ht₂ : x = (s : ℝ)/4 := by
      by_contra! hn
      exact h₂ (by simp [tail, hn])
    apply Subtype.ext
    linarith
  exact hc.add ht

private theorem family_dense (q : ℕ → Basis) (hq : Surjective q) (g : I → cantorSet)
    (hg : Injective g) (x : ℝ) (hx : x ∈ I) :
    I ⊆ closure {r : ℝ | ∃ t : I, (t : ℝ) = r ∧ 0 < family (place q g) t x} := by
  change Icc (0 : ℝ) 1 ⊆ _
  rw [← closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)]
  apply closure_minimal _ isClosed_closure
  intro r hr
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, ha, har⟩ := exists_rat_btwn (show max 0 (r-ε) < r from max_lt hr.1 (by linarith))
  obtain ⟨b, hrb, hb⟩ := exists_rat_btwn (show r < min 1 (r+ε) from lt_min hr.2 (by linarith))
  let P : Basis := ⟨(a,b), by exact_mod_cast (le_max_left _ _).trans ha.le,
    by exact_mod_cast har.trans hrb, by exact_mod_cast hb.le.trans (min_le_left _ _)⟩
  obtain ⟨n, hn⟩ := hq P
  let t := place q g n ⟨x,hx⟩
  have ht := copy_subset (slots q n).lt (place_mem q g n ⟨x,hx⟩)
  have ha' : (a : ℝ) < (t : ℝ) := by
    have hh := (slots q n).lower.trans_le ht.1
    simpa [t, hn, P] using hh
  have hb' : (t : ℝ) < (b : ℝ) := by
    have hh := ht.2.trans_lt (slots q n).upper
    simpa [t, hn, P] using hh
  refine ⟨t, ⟨t, rfl, ?_⟩, ?_⟩
  · rw [family, core_place (place_inj q hg), tail_place, add_zero]
    unfold width
    positivity
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(le_max_right (0 : ℝ) (r-ε)).trans_lt ha,
      hb.trans_le (min_le_right (1 : ℝ) (r+ε))]

private noncomputable def hosts (q : ℕ → Basis) : Set ℝ :=
  ⋃ n, Icc (slots q n).left (slots q n).right

private theorem outside_hosts_positive (q : ℕ → Basis) :
    0 < volume (I \ hosts q) := by
  have hw : (∑' n, width n) = (1/2 : ℝ) := by
    unfold width
    rw [tsum_div_const, tsum_geometric_two]
    norm_num
  have hm : volume (hosts q) ≤ ENNReal.ofReal (1/2 : ℝ) := calc
    _ ≤ ∑' n, volume (Icc (slots q n).left (slots q n).right) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal (width n) := ENNReal.tsum_le_tsum (fun n => by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (slots q n).small)
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold width; positivity) width_summable, hw]
  refine lt_of_lt_of_le ?_ le_measure_sdiff
  rw [tsub_pos_iff_lt]
  exact hm.trans_lt (by norm_num [I, Real.volume_Icc, ENNReal.ofReal_lt_one])

private noncomputable def cutoffWeights (q : ℕ → Basis) (r : ℝ) (n : ℕ) : ℝ :=
  if (slots q n).right < r then width n else 0

private theorem partial_constant (q : ℕ → Basis) (g : I → cantorSet) (hg : Injective g)
    {r x : ℝ} (hr : r ∉ hosts q) (hx : x ∈ Ioo (1/2 : ℝ) 1) :
    (∑' t : I, if (t : ℝ) ≤ r then family (place q g) t x else 0) =
      ∑' n, cutoffWeights q r n := by
  have hxI : x ∈ I := ⟨by linarith [hx.1], hx.2.le⟩
  let p := fun n => place q g n ⟨x,hxI⟩
  have hp : Injective p := inj_column (place_inj q hg) ⟨x,hxI⟩
  have hs : Summable (cutoffWeights q r) :=
    Summable.of_nonneg_of_le (fun n => by unfold cutoffWeights width; split <;> positivity)
      (fun n => by unfold cutoffWeights; split; exact le_rfl; unfold width; positivity)
      width_summable
  refine (HasSum.congr_fun ((hasSum_extend_zero hp).mpr hs.hasSum) ?_).tsum_eq
  intro t
  have ht : tail (place q g) t x = 0 := by
    have hh : x ≠ (t : ℝ)/4 := by linarith [hx.1, t.property.2]
    simp [tail, hh]
  by_cases h : t ∈ range p
  · obtain ⟨n, rfl⟩ := h
    rw [hp.extend_apply, family, core_place (place_inj q hg), ht, add_zero]
    have ht' := copy_subset (slots q n).lt (place_mem q g n ⟨x,hxI⟩)
    have hr' : r ∉ Icc (slots q n).left (slots q n).right :=
      fun h => hr (mem_iUnion.mpr ⟨n,h⟩)
    unfold cutoffWeights
    by_cases hnr : (slots q n).right < r
    · rw [if_pos hnr, if_pos (ht'.2.trans hnr.le)]
    · have hlt : r < (p n : ℝ) := by
        by_contra! h
        apply hr'
        exact ⟨ht'.1.trans h, le_of_not_gt hnr⟩
      simp [hnr, not_le.mpr hlt]
  · rw [extend_apply' _ _ _ h, family, ht, add_zero, core, dif_pos hxI, extend_apply' _ _ _ h]
    split <;> rfl

private theorem measure_zero_of_ae_not_mem {μ : Measure ℝ} {S : Set ℝ}
    (h : ∀ᵐ x ∂μ, x ∉ S) : μ S = 0 := by
  have hz := ae_iff.mp h
  change μ {x | ¬ ¬ x ∈ S} = 0 at hz
  have he : {x | ¬ ¬ x ∈ S} = S := Set.ext fun _ => not_not
  rwa [he] at hz

end OMA.P_mo_323713

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323713.main) := by
  classical
  open OMA.P_mo_323713 in
  intro h
  let _ : Nonempty Basis := ⟨⟨(0,1), by norm_num⟩⟩
  obtain ⟨q,hq⟩ := exists_surjective_nat Basis
  obtain ⟨g,hg⟩ := embed_cantor
  have h := h (family (place q g)) (family_single (place_inj q hg))
    (family_summable (place_inj q hg)) (family_dense q hq g hg)
  have hex : ∃ r ∈ I \ hosts q, ∀ᵐ x ∂(volume.restrict I),
      ¬ ContinuousWithinAt (fun x => ∑' t : I, if (t : ℝ) ≤ r then family (place q g) t x else 0) I x := by
    have hev : ¬ (∀ᵐ r ∂(volume.restrict I), r ∉ I \ hosts q) := by
      intro hnone
      have hzero := measure_zero_of_ae_not_mem hnone
      rw [Measure.restrict_apply' (measurableSet_Icc : MeasurableSet I),
        inter_eq_left.mpr (sdiff_subset : I \ hosts q ⊆ I)] at hzero
      exact (outside_hosts_positive q).ne' hzero
    by_contra! he
    exact hev (h.mono fun r hr => fun hr' => he r hr' hr)
  obtain ⟨r, hr, hbad⟩ := hex
  have he (x : ℝ) (hx : x ∈ Ioo (1/2 : ℝ) 1) :
      ContinuousWithinAt (fun x => ∑' t : I, if (t : ℝ) ≤ r then family (place q g) t x else 0) I x := by
    apply continuousWithinAt_const.congr_of_eventuallyEq
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx)] with y hy
      exact partial_constant q g hg hr.2 hy
    · exact partial_constant q g hg hr.2 hx
  have hnull : volume (Ioo (1/2 : ℝ) 1) = 0 := by
    have hh := hbad.mono (fun x hx => fun hm => hx (he x hm))
    have hzero := measure_zero_of_ae_not_mem hh
    have hsub : Ioo (1/2 : ℝ) 1 ⊆ I := fun _ hx => ⟨by linarith [hx.1], hx.2.le⟩
    rwa [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub] at hzero
  norm_num [Real.volume_Ioo] at hnull
