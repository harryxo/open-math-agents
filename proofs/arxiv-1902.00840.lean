import OMAStatements.S_arxiv_1902_00840
import Mathlib

/-!
A group-valued function is small when it differs from the identity on a set of
small measure. Finite tables allow a free generator to realize a prescribed
interval restriction in every coordinate of a given basic neighborhood. The
coordinates also include constant evaluations that separate distinct words.

Source: https://arxiv.org/abs/1902.00840
Credit: @harryxo
-/

open MeasureTheory Filter Topology
open scoped ENNReal Classical

namespace OMA.P_arxiv_1902_00840

universe v

private def Functions (G : Type v) := ℝ → G

private instance [Group G] : Group (Functions G) :=
  inferInstanceAs (Group (ℝ → G))

private noncomputable def unitMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc 0 1)

private noncomputable def mismatch {G : Type v} (f g : Functions G) : ℝ≥0∞ :=
  unitMeasure {x | f x ≠ g x}

private theorem mismatch_triangle {G : Type v} (f g h : Functions G) :
    mismatch f h ≤ mismatch f g + mismatch g h := by
  refine (measure_mono (μ := unitMeasure) ?_).trans (measure_union_le _ _)
  intro x hx
  by_cases hfg : f x = g x
  · exact Or.inr fun hgh => hx (hfg.trans hgh)
  · exact Or.inl hfg

private noncomputable instance {G : Type v} : PseudoEMetricSpace (Functions G) :=
  PseudoEMetricSpace.ofEDist mismatch
    (fun f => by simp [mismatch])
    (fun f g => by simp only [mismatch, ne_comm])
    mismatch_triangle

private theorem mismatch_mul {G : Type v} [Group G] (f g h k : Functions G) :
    mismatch (f * g) (h * k) ≤ mismatch f h + mismatch g k := by
  refine (measure_mono (μ := unitMeasure) ?_).trans (measure_union_le _ _)
  intro x hx
  by_cases hfh : f x = h x
  · right
    intro hgk
    exact hx (show f x * g x = h x * k x by rw [hfh, hgk])
  · exact Or.inl hfh

private instance {G : Type v} [Group G] : IsTopologicalGroup (Functions G) where
  continuous_mul := by
    apply LipschitzWith.continuous (K := 2)
    intro p q
    change mismatch (p.1 * p.2) (q.1 * q.2) ≤ _
    refine (mismatch_mul _ _ _ _).trans ?_
    rw [Prod.edist_eq, ENNReal.coe_ofNat, two_mul]
    exact add_le_add (le_sup_left : edist p.1 q.1 ≤ _) (le_sup_right : edist p.2 q.2 ≤ _)
  continuous_inv := by
    apply LipschitzWith.continuous (K := 1)
    intro f g
    change mismatch f⁻¹ g⁻¹ ≤ (1 : ℝ≥0∞) * mismatch f g
    simpa only [one_mul, mismatch] using
      (le_of_eq (congrArg unitMeasure (Set.ext fun x => by
        change (f x)⁻¹ ≠ (g x)⁻¹ ↔ f x ≠ g x
        simp)))

private theorem mismatch_one_le {G : Type v} [Group G] (f : Functions G) {s : Set ℝ}
    (h : ∀ x ∉ s, f x = 1) : mismatch f 1 ≤ unitMeasure s :=
  measure_mono (μ := unitMeasure) fun x hx => by
    by_contra hs
    exact hx (h x hs)

private theorem mismatch_one_eq_zero {G : Type v} [Group G] (f : Functions G)
    (h : ∀ x ∈ Set.Ioc (0 : ℝ) 1, f x = 1) : mismatch f 1 = 0 := by
  have hzero : unitMeasure (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
    simp [unitMeasure, Measure.restrict_apply measurableSet_Ioc.compl]
  exact le_antisymm ((mismatch_one_le f (by simpa using h)).trans_eq hzero) bot_le

private theorem constant_mismatch {G : Type v} {f g : G} (h : f ≠ g) :
    mismatch (fun _ => f) (fun _ => g) = 1 := by
  simp [mismatch, h, unitMeasure, Real.volume_Ioc]

private def cell (n j : ℕ) : Set ℝ :=
  Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n)

private theorem cell_mass (n j : ℕ) :
    unitMeasure (cell n j) ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
  have h : unitMeasure (cell n j) ≤ volume (cell n j) :=
    Measure.restrict_apply_le _ _
  refine h.trans (le_of_eq ?_)
  rw [cell, Real.volume_Ioc, ← sub_div]
  congr 2
  ring

private theorem unique_cell {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ i : Fin n, x ∈ cell n i ∧ ∀ j : Fin n, x ∈ cell n j → j = i := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcov : x ∈ ⋃ j ∈ Finset.range n, cell n j := by
    have hcover := Ioc_subset_biUnion_Ioc n (fun j => (j : ℝ) / (n : ℝ))
    simp only [Nat.cast_zero, zero_div, div_self hpos.ne', Nat.cast_add, Nat.cast_one] at hcover
    exact hcover hx
  simp only [Set.mem_iUnion, Finset.mem_range] at hcov
  obtain ⟨i, hi, hxi⟩ := hcov
  refine ⟨⟨i, hi⟩, hxi, fun j hxj => Fin.ext ?_⟩
  rcases lt_trichotomy j.val i with hji | hji | hij
  · have hle : (j.val : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hji
    exact False.elim ((not_lt_of_ge (hxj.2.trans (div_le_div_of_nonneg_right hle hpos.le))) hxi.1)
  · exact hji
  · have hle : (i : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    exact False.elim ((not_lt_of_ge (hxi.2.trans (div_le_div_of_nonneg_right hle hpos.le))) hxj.1)

private abbrev StepFunctionCode (ι : Type v) := FreeGroup (List (ℕ × ℕ) × FreeGroup ι)

private noncomputable def generatorFunction {ι : Type v}
    (a : List (ℕ × ℕ) × FreeGroup ι) : Functions (FreeGroup ι) :=
  fun x => if ∀ c ∈ a.1, x ∈ cell c.1 c.2 then a.2 else 1

private noncomputable def evaluate {ι : Type v} : StepFunctionCode ι →* Functions (FreeGroup ι) :=
  FreeGroup.lift generatorFunction

private noncomputable def restrictCell {G : Type v} [Group G] (n j : ℕ) :
    Functions G →* Functions G where
  toFun f x := if x ∈ cell n j then f x else 1
  map_one' := by
    funext x
    change (if x ∈ cell n j then (1 : G) else 1) = 1
    simp
  map_mul' f g := by
    funext x
    change (if x ∈ cell n j then f x * g x else 1) =
      (if x ∈ cell n j then f x else 1) * (if x ∈ cell n j then g x else 1)
    by_cases hx : x ∈ cell n j <;> simp [hx]

private def restrictCode {ι : Type v} (n j : ℕ) : StepFunctionCode ι →* StepFunctionCode ι :=
  FreeGroup.map fun a => ((n, j) :: a.1, a.2)

private theorem evaluate_restrict {ι : Type v} (n j : ℕ) (a : StepFunctionCode ι) :
    evaluate (restrictCode n j a) = restrictCell n j (evaluate a) := by
  suffices evaluate.comp (restrictCode n j) = (restrictCell n j).comp evaluate by
    exact DFunLike.congr_fun this a
  apply FreeGroup.ext_hom
  intro b
  funext x
  simp only [MonoidHom.comp_apply, restrictCode, FreeGroup.map.of, evaluate,
    FreeGroup.lift_apply_of]
  change (if ∀ c ∈ (n, j) :: b.1, x ∈ cell c.1 c.2 then b.2 else 1) =
    if x ∈ cell n j then generatorFunction b x else 1
  simp only [List.forall_mem_cons]
  by_cases hx : x ∈ cell n j <;> simp [generatorFunction, hx]

private abbrev Table (ι : Type v) := Finset ι →₀ Additive (StepFunctionCode ι)

private noncomputable def codeEquiv (ι : Type v) [Infinite ι] : ι ≃ Table ι × ℕ := by
  open Cardinal in
  have hι := aleph0_le_mk ι
  open Cardinal in
  have hG : Cardinal.mk (FreeGroup ι) = Cardinal.mk ι := by
    rw [mk_freeGroup, max_eq_left hι]
  open Cardinal in
  have hcount : Cardinal.mk (List (ℕ × ℕ)) = ℵ₀ := by
    exact mk_list_eq_aleph0 _
  open Cardinal in
  have hStepFunctionCode : Cardinal.mk (StepFunctionCode ι) = Cardinal.mk ι := by
    rw [StepFunctionCode, mk_freeGroup, mk_prod, lift_uzero, hG, hcount, lift_aleph0,
      mul_comm, mul_eq_max_of_aleph0_le_left hι aleph0_ne_zero, max_eq_left hι, max_eq_left hι]
  open Cardinal in
  have hTable : Cardinal.mk (Table ι) = Cardinal.mk ι := by
    rw [Table, mk_finsupp_of_infinite, mk_finset_of_infinite]
    change max (Cardinal.mk ι) (Cardinal.mk (StepFunctionCode ι)) = Cardinal.mk ι
    rw [hStepFunctionCode, max_self]
  open Cardinal in
  exact Nonempty.some (Cardinal.eq.mp (by
    rw [mk_prod, lift_uzero, mk_nat, lift_aleph0, hTable,
      mul_eq_max_of_aleph0_le_left hι aleph0_ne_zero, max_eq_left hι]))

private noncomputable def coordCode {ι : Type v} (e : ι ≃ Table ι × ℕ)
    (E : Finset ι) : FreeGroup ι →* StepFunctionCode ι := by
  classical
  exact FreeGroup.lift fun x =>
    if x ∈ E then FreeGroup.of ([], FreeGroup.of x) else ((e x).1 E).toMul

private noncomputable def coord {ι : Type v} (e : ι ≃ Table ι × ℕ)
    (E : Finset ι) : FreeGroup ι →* Functions (FreeGroup ι) :=
  evaluate.comp (coordCode e E)

private theorem coord_of_mem {ι : Type v} (e : ι ≃ Table ι × ℕ) {E : Finset ι}
    {x : ι} (hx : x ∈ E) :
    coord e E (FreeGroup.of x) = fun _ => FreeGroup.of x := by
  classical
  simp only [coord, MonoidHom.comp_apply, coordCode, FreeGroup.lift_apply_of, if_pos hx, evaluate]
  funext t
  simp [generatorFunction]

private theorem eventually_constant {ι : Type v} (e : ι ≃ Table ι × ℕ) (g : FreeGroup ι) :
    ∃ D : Finset ι, ∀ E, D ⊆ E → coord e E g = fun _ => g := by
  classical
  induction g using FreeGroup.induction_on with
  | C1 =>
    exact ⟨∅, fun E _ => (coord e E).map_one⟩
  | of x =>
    exact ⟨{x}, fun E h => coord_of_mem e (h (Finset.mem_singleton_self x))⟩
  | inv_of x IH =>
    obtain ⟨D, hD⟩ := IH
    exact ⟨D, fun E h => by rw [map_inv, hD E h]; rfl⟩
  | mul g h IHg IHh =>
    obtain ⟨D, hD⟩ := IHg
    obtain ⟨D', hD'⟩ := IHh
    exact ⟨D ∪ D', fun E hE => by
      rw [map_mul, hD E ((Finset.subset_union_left).trans hE),
        hD' E ((Finset.subset_union_right).trans hE)]
      rfl⟩

-- Repetition by a natural number allows the chosen generator to avoid all
-- generators reserved for separation in the specified coordinates.
private theorem realize {ι : Type v} (e : ι ≃ Table ι × ℕ)
    (S : Finset (Finset ι)) (v : Finset ι → StepFunctionCode ι) :
    ∃ x : ι, ∀ E ∈ S, coordCode e E (FreeGroup.of x) = v E := by
  classical
  let t : Table ι := Finsupp.onFinset S (fun E => if E ∈ S then Additive.ofMul (v E) else 0)
    (fun E hE => by by_contra h; simp [h] at hE)
  let f : ℕ → ι := fun n => e.symm (t, n)
  have hf : Function.Injective f := fun m n h => congrArg Prod.snd (e.symm.injective h)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective hf).exists_notMem_finset (S.biUnion id)
  refine ⟨f n, fun E hE => ?_⟩
  have hnE : f n ∉ E := fun h => hn (Finset.mem_biUnion.mpr ⟨E, hE, h⟩)
  simp [coordCode, hnE, f, t, hE, Finsupp.onFinset_apply]

private noncomputable def embeddingHom {ι : Type v} (e : ι ≃ Table ι × ℕ) :
    FreeGroup ι →* (Finset ι → SeparationQuotient (Functions (FreeGroup ι))) :=
  MonoidHom.pi fun E => SeparationQuotient.mkMonoidHom.comp (coord e E)

private theorem embedding_injective {ι : Type v} (e : ι ≃ Table ι × ℕ) :
    Function.Injective (embeddingHom e) := by
  classical
  intro g h heq
  by_contra hgh
  obtain ⟨D, hD⟩ := eventually_constant e g
  obtain ⟨D', hD'⟩ := eventually_constant e h
  have he := congrFun heq (D ∪ D')
  change SeparationQuotient.mk (coord e (D ∪ D') g) =
    SeparationQuotient.mk (coord e (D ∪ D') h) at he
  rw [SeparationQuotient.mk_eq_mk, EMetric.inseparable_iff,
    hD _ Finset.subset_union_left, hD' _ Finset.subset_union_right] at he
  change mismatch (fun _ => g) (fun _ => h) = 0 at he
  simp [constant_mismatch hgh] at he


private theorem prod_ofFn_unique {G : Type*} [Monoid G] {n : ℕ}
    (f : Fin n → G) (i : Fin n) (hi : ∀ j, j ≠ i → f j = 1) :
    (List.ofFn f).prod = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ (fun j => ?_) i hi
    · intro h
      rw [List.prod_eq_one (fun a ha => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact h j.succ (Fin.succ_ne_zero _)), mul_one]
    · intro h
      rw [h 0 ((Fin.succ_ne_zero _).symm), one_mul]
      exact ih _ _ (fun k hkj => h k.succ (fun he => hkj (Fin.succ_injective _ he)))

private theorem enough_cells {ι : Type*} (S : Finset ι) {ε : ι → ℝ≥0∞}
    (hε : ∀ i ∈ S, 0 < ε i) :
    ∃ n : ℕ, 0 < n ∧ ∀ i ∈ S, ENNReal.ofReal (1 / (n : ℝ)) < ε i := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, ENNReal.ofReal (1 / (n : ℝ)) < ε i := by
    rw [eventually_all_finset]
    intro i hi
    obtain ⟨r, _, hrp, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp (hε i hi)
    have hr' : 0 < r := by simpa using hrp
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr'
    refine (eventually_ge_atTop (k + 1)).mono fun n hn => ?_
    have hkpos : 0 < (k : ℝ) + 1 := by positivity
    have hkn : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    exact ((ENNReal.ofReal_lt_ofReal_iff hr').2
      ((one_div_le_one_div_of_le hkpos hkn).trans_lt hk)).trans hrε
  exact ((eventually_gt_atTop 0).and h).exists

-- The selected generators recover the word on the full unit interval when multiplied.
private theorem cut_product {ι : Type v} (e : ι ≃ Table ι × ℕ)
    (S : Finset (Finset ι)) (g : FreeGroup ι) {n : ℕ} (hn : 0 < n) :
    ∃ w : Fin n → FreeGroup ι,
      (∀ E ∈ S, ∀ j, coord e E (w j) = restrictCell n j (coord e E g)) ∧
      (∀ E ∈ S, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        coord e E ((List.ofFn w).prod) x = coord e E g x) := by
  classical
  have hex : ∀ j : Fin n, ∃ x : ι, ∀ E ∈ S,
      coordCode e E (FreeGroup.of x) = restrictCode n j (coordCode e E g) :=
    fun j => realize e S fun E => restrictCode n j (coordCode e E g)
  choose a ha using hex
  let w : Fin n → FreeGroup ι := fun j => FreeGroup.of (a j)
  have hw (E) (hE : E ∈ S) (j : Fin n) :
      coord e E (w j) = restrictCell n j (coord e E g) := by
    change evaluate (coordCode e E (FreeGroup.of (a j))) =
      restrictCell n j (evaluate (coordCode e E g))
    rw [ha j E hE, evaluate_restrict]
  refine ⟨w, hw, fun E hE x hx => ?_⟩
  obtain ⟨i, hi, hu⟩ := unique_cell hn hx
  let evalAt : Functions (FreeGroup ι) →* FreeGroup ι :=
    Pi.evalMonoidHom (fun _ : ℝ => FreeGroup ι) x
  let φ := evalAt.comp (coord e E)
  change φ (List.ofFn w).prod = coord e E g x
  rw [map_list_prod, List.map_ofFn, prod_ofFn_unique _ i]
  · change coord e E (w i) x = coord e E g x
    rw [hw E hE]
    change (if x ∈ cell n i then coord e E g x else 1) = _
    exact if_pos hi
  · intro j hj
    change coord e E (w j) x = 1
    rw [hw E hE]
    change (if x ∈ cell n j then coord e E g x else 1) = _
    exact if_neg fun hxj => hj (hu j hxj)

private noncomputable abbrev constructedTopology {ι : Type v} (e : ι ≃ Table ι × ℕ) :
    TopologicalSpace (FreeGroup ι) :=
  TopologicalSpace.induced (embeddingHom e) inferInstance

private theorem constructed_hasSSGP {ι : Type v} (e : ι ≃ Table ι × ℕ) :
    OMA.S_arxiv_1902_00840.HasSSGPTopology ι (constructedTopology e) := by
  classical
  let _ := constructedTopology e
  refine ⟨topologicalGroup_induced (embeddingHom e),
    (show IsEmbedding (embeddingHom e) from ⟨⟨rfl⟩, embedding_injective e⟩).t2Space, ?_⟩
  intro U hU h1 g
  have hnb : U ∈ 𝓝 (1 : FreeGroup ι) := hU.mem_nhds h1
  change U ∈ @nhds _ (TopologicalSpace.induced (embeddingHom e) _) 1 at hnb
  rw [nhds_induced, Filter.mem_comap, map_one] at hnb
  obtain ⟨V, hV, hVU⟩ := hnb
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨S, T, hT, hST⟩ := hV
  have hb (E : Finset ι) :
      (SeparationQuotient.mk : Functions (FreeGroup ι) → _) ⁻¹' T E ∈
        𝓝 (1 : Functions (FreeGroup ι)) := by
    apply SeparationQuotient.continuous_mk.continuousAt
    exact hT E
  choose ε hε hball using fun E => EMetric.mem_nhds_iff.mp (hb E)
  have hsmall (a : FreeGroup ι)
      (ha : ∀ E ∈ S, mismatch (coord e E a) 1 < ε E) : a ∈ U := by
    apply hVU
    apply hST
    intro E hE
    have hmem := hball E (show coord e E a ∈ Metric.eball 1 (ε E) from ha E hE)
    exact hmem
  obtain ⟨n, hn, hsize⟩ := enough_cells S fun E _ => hε E
  obtain ⟨w, hw, hp⟩ := cut_product e S g hn
  let p := (List.ofFn w).prod
  let f : Fin (n + 1) → FreeGroup ι := Fin.cases (g * p⁻¹) w
  refine ⟨n + 1, f, ?_, ?_⟩
  · rw [List.ofFn_succ, List.prod_cons]
    change g = (g * p⁻¹) * p
    simp
  · intro i a ha
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    apply hsmall
    intro E hE
    rw [map_zpow]
    refine Fin.cases ?_ (fun j => ?_) i
    · change mismatch ((coord e E (g * p⁻¹)) ^ z) 1 < ε E
      rw [mismatch_one_eq_zero]
      · exact hε E
      · intro x hx
        change (coord e E (g * p⁻¹) x) ^ z = 1
        rw [map_mul, map_inv]
        change (coord e E g x * (coord e E p x)⁻¹) ^ z = 1
        rw [hp E hE x hx, mul_inv_cancel, one_zpow]
    · change mismatch ((coord e E (w j)) ^ z) 1 < ε E
      rw [hw E hE j]
      refine ((mismatch_one_le _ (s := cell n j) ?_).trans (cell_mass n j)).trans_lt (hsize E hE)
      intro x hx
      change (if x ∈ cell n j then coord e E g x else 1) ^ z = 1
      rw [if_neg hx, one_zpow]

end OMA.P_arxiv_1902_00840

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_00840.main := by
  intro ι hι
  let _ : Infinite ι := hι
  exact ⟨_, OMA.P_arxiv_1902_00840.constructed_hasSSGP
    (OMA.P_arxiv_1902_00840.codeEquiv ι)⟩
