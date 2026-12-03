import OMAStatements.S_mo_415983
import Mathlib

open Set Filter
open scoped Topology

namespace OMA.P_mo_415983

private abbrev sectionOfCube {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  Icc 0 1 ∩ (V : Set (Fin n → ℝ))

private def active {n : ℕ} (x : Fin n → ℝ) : Set (Fin n) := {i | x i = 0 ∨ x i = 1}

private theorem zero_of_active {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)}
    {x : Fin n → ℝ} (hx : x ∈ (sectionOfCube V).extremePoints ℝ) (v : V)
    (hv : ∀ i ∈ active x, v.val i = 0) : v = 0 := by
  have hxV := hx.1.2
  have hbox := mem_Icc.mp hx.1.1
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Fin n,
      x i - t * v.val i ∈ Icc (0 : ℝ) 1 ∧ x i + t * v.val i ∈ Icc (0 : ℝ) 1 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ active x
    · have hxi : x i ∈ Icc (0 : ℝ) 1 := ⟨hbox.1 i, hbox.2 i⟩
      exact Eventually.of_forall fun t => by
        simpa only [hv i hi, mul_zero, sub_zero, add_zero] using And.intro hxi hxi
    · have hi' : x i ∈ Ioo (0 : ℝ) 1 := by
        change ¬ (x i = 0 ∨ x i = 1) at hi
        exact ⟨lt_of_le_of_ne (hbox.1 i) (Ne.symm fun h => hi (Or.inl h)),
          lt_of_le_of_ne (hbox.2 i) (fun h => hi (Or.inr h))⟩
      have hminus : Tendsto (fun t : ℝ => x i - t * v.val i) (𝓝 0) (𝓝 (x i)) := by
        have hc : Continuous (fun t : ℝ => x i - t * v.val i) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
      have hplus : Tendsto (fun t : ℝ => x i + t * v.val i) (𝓝 0) (𝓝 (x i)) := by
        have hc : Continuous (fun t : ℝ => x i + t * v.val i) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
      filter_upwards [hminus.eventually (Ioo_mem_nhds hi'.1 hi'.2),
        hplus.eventually (Ioo_mem_nhds hi'.1 hi'.2)] with t hm hp
      exact ⟨Ioo_subset_Icc_self hm, Ioo_subset_Icc_self hp⟩
  have hpunctured : ∀ᶠ t : ℝ in 𝓝[≠] 0, (∀ i : Fin n,
      x i - t * v.val i ∈ Icc (0 : ℝ) 1 ∧ x i + t * v.val i ∈ Icc (0 : ℝ) 1) ∧ t ≠ 0 :=
    (hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, ht, ht0⟩ := hpunctured.exists
  have hm : x - t • v.val ∈ sectionOfCube V :=
    ⟨⟨fun i => (ht i).1.1, fun i => (ht i).1.2⟩, V.sub_mem hxV (V.smul_mem t v.property)⟩
  have hp : x + t • v.val ∈ sectionOfCube V :=
    ⟨⟨fun i => (ht i).2.1, fun i => (ht i).2.2⟩, V.add_mem hxV (V.smul_mem t v.property)⟩
  have heq := hx.2 hm hp (mem_openSegment_sub_add (𝕜 := ℝ) x (t • v.val))
  apply Subtype.ext
  exact (smul_eq_zero.mp (sub_eq_self.mp heq)).resolve_left ht0

private def coordinate {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (i : Fin n) : Module.Dual ℝ V :=
  (LinearMap.proj i).comp V.subtype

private theorem identifying_coordinates {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)}
    {x : Fin n → ℝ} (hx : x ∈ (sectionOfCube V).extremePoints ℝ) :
    ∃ s : Finset (Fin n), s.card = Module.finrank ℝ V ∧ (∀ i ∈ s, i ∈ active x) ∧
      ∀ (y z : Fin n → ℝ), y ∈ V → z ∈ V → (∀ i ∈ s, y i = z i) → y = z := by
  classical
  let f : active x → Module.Dual ℝ V := fun i => coordinate V i.val
  let W := Submodule.span ℝ (range f)
  have hco : W.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun v hv => (Submodule.mem_bot ℝ).mpr ?_
    apply zero_of_active hx v
    intro i hi
    exact (Submodule.mem_dualCoannihilator v).mp hv (f ⟨i, hi⟩)
      (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have hW : W = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hco,
      Submodule.dualAnnihilator_bot]
  obtain ⟨κ, a, ha, hspan, hind⟩ := exists_linearIndependent' ℝ f
  have htop : Submodule.span ℝ (range (f ∘ a)) = ⊤ := hspan.trans hW
  let e : κ ↪ Fin n := ⟨fun j => (a j).val, fun _ _ h => ha (Subtype.ext h)⟩
  let _ : Finite κ := Finite.of_injective e e.injective
  let _ : Fintype κ := Fintype.ofFinite κ
  let s := Finset.univ.map e
  let b := Module.Basis.mk hind htop.ge
  have hcard : s.card = Module.finrank ℝ V := by
    rw [Finset.card_map, Finset.card_univ, ← Module.finrank_eq_card_basis b,
      Subspace.dual_finrank_eq]
  refine ⟨s, hcard, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact (a j).property
  · intro y z hy hz hyz
    let v : V := ⟨y - z, V.sub_mem hy hz⟩
    have hv : v ∈ (Submodule.span ℝ (range (f ∘ a))).dualCoannihilator := by
      rw [← SetLike.mem_coe, Submodule.coe_dualCoannihilator_span]
      rintro _ ⟨j, rfl⟩
      exact sub_eq_zero.mpr (hyz (e j) (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    rw [htop, Submodule.dualCoannihilator_top] at hv
    exact sub_eq_zero.mp (congrArg Subtype.val ((Submodule.mem_bot ℝ).mp hv))

private abbrev Supports (n m : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard m)

private abbrev Mixed {n : ℕ} (s : Finset (Fin n)) :=
  {b : s → Bool // b ≠ (fun _ => false) ∧ b ≠ (fun _ => true)}

private theorem card_mixed {n : ℕ} (s : Finset (Fin n)) :
    Fintype.card (Mixed s) = 2 ^ s.card - 2 := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi⟩ := hs
    have hd : (fun _ : s => true) ≠ (fun _ : s => false) := fun h =>
      Bool.noConfusion (congrFun h ⟨i, hi⟩)
    let t := (Finset.univ : Finset (s → Bool)).erase (fun _ => false)
    have ht : (fun _ => true) ∈ t := by simp [t, hd]
    have h := Fintype.card_of_subtype (p := fun b : s → Bool =>
      b ≠ (fun _ => false) ∧ b ≠ (fun _ => true)) (t.erase (fun _ => true))
      (by intro b; simp [t, and_comm])
    rw [h, Finset.card_erase_of_mem ht, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Nat.sub_sub]
  · have he : IsEmpty (Mixed s) := ⟨fun b => b.property.1 (funext fun i => (hs ⟨i, i.property⟩).elim)⟩
    let _ := he
    have hs0 : s.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hs)
    rw [Fintype.card_of_isEmpty, hs0]
    norm_num

private theorem card_codes (n m : ℕ) :
    Fintype.card (Σ s : Supports n m, Mixed s.val) = n.choose m * (2 ^ m - 2) := by
  classical
  rw [Fintype.card_sigma]
  have h (s : Supports n m) : Fintype.card (Mixed s.val) = 2 ^ m - 2 := by
    rw [card_mixed, (Finset.mem_powersetCard.mp s.property).2]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

private theorem away_from_diagonal_count {n m : ℕ} (V : Submodule ℝ (Fin n → ℝ))
    (hdim : Module.finrank ℝ V = m) (h1 : (1 : Fin n → ℝ) ∈ V) :
    ((sectionOfCube V).extremePoints ℝ \ {0, 1}).encard ≤
      ((n.choose m * (2 ^ m - 2) : ℕ) : ℕ∞) := by
  classical
  let U := (sectionOfCube V).extremePoints ℝ \ {0, 1}
  have hV (x : U) : x.val ∈ V := x.property.1.1.2
  have h0 (x : U) : x.val ≠ 0 := fun h => x.property.2 (by simp [h])
  have hOne (x : U) : x.val ≠ 1 := fun h => x.property.2 (by simp [h])
  choose s hc ha hinj using fun x : U => identifying_coordinates x.property.1
  let bit (x : U) (i : s x) := decide (x.val i.val = 1)
  have hbit (x : U) (i : s x) : x.val i.val = if bit x i then 1 else 0 := by
    rcases ha x i i.property with hi | hi <;> simp [bit, hi]
  have hmixed (x : U) : (bit x ≠ (fun _ => false)) ∧ (bit x ≠ (fun _ => true)) := by
    constructor
    · intro he
      apply h0 x (hinj x x.val 0 (hV x) V.zero_mem ?_)
      intro i hi
      simpa [he] using hbit x ⟨i, hi⟩
    · intro he
      apply hOne x (hinj x x.val 1 (hV x) h1 ?_)
      intro i hi
      simpa [he] using hbit x ⟨i, hi⟩
  let encode (x : U) : Σ r : Supports n m, Mixed r.val :=
    ⟨⟨s x, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hc x).trans hdim⟩⟩,
      ⟨bit x, hmixed x⟩⟩
  have he : Function.Injective encode := by
    intro x y h
    have hs : s x = s y := congrArg (fun p : Σ r : Supports n m, Mixed r.val => p.1.val) h
    apply Subtype.ext (hinj x x.val y.val (hV x) (hV y) ?_)
    intro i hi
    have hj : i ∈ s y := hs ▸ hi
    let getBit (p : Σ r : Supports n m, Mixed r.val) : Option Bool :=
      if hmem : i ∈ p.1.val then some (p.2.val ⟨i, hmem⟩) else none
    have hget := congrArg getBit h
    have hb : bit x ⟨i, hi⟩ = bit y ⟨i, hj⟩ := by
      simpa only [getBit, encode, dif_pos hi, dif_pos hj, Option.some.injEq] using hget
    rw [hbit x ⟨i, hi⟩, hbit y ⟨i, hj⟩, hb]
  have hle := ENat.card_le_card_of_injective he
  rw [ENat.card_eq_coe_fintype_card (α := Σ r : Supports n m, Mixed r.val), card_codes] at hle
  exact hle

end OMA.P_mo_415983

open OMA.P_mo_415983

theorem OMA.solution : type_of% @OMA.S_mo_415983.main := by
  intro n m V hdim h1
  let S := (sectionOfCube V).extremePoints ℝ
  let endpoints : Set (Fin n → ℝ) := {0, 1}
  have hend : endpoints.encard ≤ 2 := by
    calc
      endpoints.encard ≤ ({1} : Set (Fin n → ℝ)).encard + 1 := Set.encard_insert_le _ _
      _ = 2 := by rw [Set.encard_singleton, one_add_one_eq_two]
  calc
    S.encard ≤ ((S \ endpoints) ∪ endpoints).encard := Set.encard_mono (Set.subset_sdiff_union _ _)
    _ ≤ (S \ endpoints).encard + endpoints.encard := Set.encard_union_le _ _
    _ ≤ (↑(n.choose m * (2 ^ m - 2)) : ℕ∞) + 2 :=
      add_le_add (away_from_diagonal_count V hdim h1) hend
    _ = (↑(2 + n.choose m * (2 ^ m - 2)) : ℕ∞) := by rw [Nat.cast_add, add_comm]; rfl
