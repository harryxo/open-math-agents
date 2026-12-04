import OMAStatements.S_mo_469694
import Mathlib

namespace OMA.P_mo_469694

open Filter
open scoped Topology

variable {X : Type*} [MetricSpace X]

private theorem finite_code [CompactSpace X] {r : ℝ} (hr : 0 < r) :
    ∃ D : ℕ, ∃ code : X → Fin D,
      ∀ x y, code x = code y → dist x y < r := by
  classical
  obtain ⟨S, _, hfin, hcover⟩ :=
    finite_cover_balls_of_compact (X := X) isCompact_univ (half_pos hr)
  have hball (x : X) : ∃ z : S, dist x z < r / 2 := by
    have hx := hcover (Set.mem_univ x)
    simp only [Set.mem_iUnion, Metric.mem_ball] at hx
    obtain ⟨z, hz, hd⟩ := hx
    exact ⟨⟨z, hz⟩, hd⟩
  choose center hcenter using hball
  letI := hfin.fintype
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, fun x => e (center x), ?_⟩
  intro x y h
  have he : center x = center y := e.injective h
  have hx := hcenter x
  have hy := hcenter y
  rw [← he] at hy
  have htri := dist_triangle x (center x).1 y
  rw [dist_comm (center x).1 y] at htri
  linarith

private theorem late_pair (g : X → X) (ε r : ℝ) {D B m N : ℕ}
    (orbitCode : X → Fin D) (nearCode : X → Fin B)
    (horbit : ∀ x y, orbitCode x = orbitCode y → dist x y < ε)
    (hnear : ∀ x y, nearCode x = nearCode y → dist x y < r)
    (K : Finset X) (hcard : B * D ^ m < K.card)
    (hsep : ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      ∃ i < N, ε < dist (g^[i] x) (g^[i] y)) :
    ∃ x ∈ K, ∃ y ∈ K, ∃ i < N,
      m ≤ i ∧ ε < dist (g^[i] x) (g^[i] y) ∧ dist x y < r := by
  classical
  let encode (x : K) : Fin B × (Fin m → Fin D) :=
    (nearCode x, fun j => orbitCode (g^[j.val] (x : X)))
  obtain ⟨x, y, hxy, hcode⟩ := Fintype.exists_ne_map_eq_of_card_lt encode
    (by simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe] using hcard)
  obtain ⟨i, hiN, hi⟩ := hsep x x.2 y y.2 (fun h => hxy (Subtype.ext h))
  have hmi : m ≤ i := by
    by_contra! him
    have heq := congrFun (congrArg Prod.snd hcode) (⟨i, him⟩ : Fin m)
    exact (not_lt_of_ge hi.le) (horbit _ _ heq)
  exact ⟨x, x.2, y, y.2, i, hiN, hmi, hi, hnear _ _ (congrArg Prod.fst hcode)⟩

private theorem div_lower {D N : ℕ} (hD : 0 < D) (hN : 2 * D ≤ N) :
    (N : ℝ) / (2 * (D : ℝ)) ≤ (N / D : ℕ) := by
  have hmod := Nat.mod_lt N hD
  have hsum := Nat.mod_add_div N D
  have hwide : (N : ℝ) < (D : ℝ) * ((N / D : ℕ) : ℝ) + (D : ℝ) := by
    exact_mod_cast (show N < D * (N / D) + D by omega)
  have htwo : (2 : ℝ) * (D : ℝ) ≤ N := by exact_mod_cast hN
  rw [div_le_iff₀ (by positivity)]
  linarith only [hwide, htwo]

private theorem find_pairs [CompactSpace X] (g : X → X) (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (K : ℕ → Finset X)
    (hsize : ∀ k, Real.exp (c * (n k : ℝ)) < ((K k).card : ℝ))
    (hsep : ∀ k, ∀ x ∈ K k, ∀ y ∈ K k, x ≠ y →
      ∃ i < n k, ε < dist (g^[i] x) (g^[i] y)) :
    ∃ (x y : ℕ → X) (t : ℕ → ℕ) (a : ℕ → ℝ),
      Tendsto a atTop (𝓝 0) ∧
      (∀ k, x k ≠ y k ∧ 1 ≤ t k ∧ t k ≤ n k ∧
        ε < dist (g^[t k] (x k)) (g^[t k] (y k)) ∧ dist (x k) (y k) < a k) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, δ * (n k : ℝ) ≤ (t k : ℝ) := by
  classical
  obtain ⟨C, orbitCode, horbit⟩ := finite_code (X := X) hε
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (2 * (C : ℝ) / c)
  let D := D₀ + 1
  have hD : 0 < D := Nat.zero_lt_succ _
  have hbase : (C : ℝ) ≤ Real.exp ((c / 2) * (D : ℝ)) := by
    have hDc : (D₀ : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast (show D₀ ≤ D from Nat.le_succ D₀)
    have hmul := (div_lt_iff₀ hc).1 (hD₀.trans_le hDc)
    have hlin := Real.add_one_le_exp ((c / 2) * (D : ℝ))
    linarith only [hmul, hlin]
  let m (k : ℕ) := n k / D
  let initial (p : (X × X) × ℕ) := dist p.1.1 p.1.2
  let separated (p : (X × X) × ℕ) :=
    ε < dist (g^[p.2] p.1.1) (g^[p.2] p.1.2)
  let P (k : ℕ) : Finset ((X × X) × ℕ) :=
    (((K k ×ˢ K k) ×ˢ Finset.range (n k)).filter
      fun p => (1 ≤ p.2 ∧ m k ≤ p.2) ∧ separated p)
  have memP (k : ℕ) (p : (X × X) × ℕ) :
      p ∈ P k ↔ ((p.1.1 ∈ K k ∧ p.1.2 ∈ K k) ∧ p.2 < n k) ∧
        (1 ≤ p.2 ∧ m k ≤ p.2) ∧ separated p := by
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  -- The prefix labels and the initial ball label together have fewer choices than K k.
  have hgood (r : ℝ) (hr : 0 < r) : ∀ᶠ k in atTop, ∃ p ∈ P k, initial p < r := by
    obtain ⟨B, nearCode, hnear⟩ := finite_code (X := X) hr
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (B : ℝ) / c)
    filter_upwards [hn.eventually (eventually_ge_atTop (max D N))] with k hk
    have hkD : D ≤ n k := (le_max_left _ _).trans hk
    have hkN : (N : ℝ) ≤ (n k : ℝ) := by
      exact_mod_cast ((le_max_right D N).trans hk)
    have hm : 1 ≤ m k := (Nat.le_div_iff_mul_le hD).2 (by simpa using hkD)
    have hB : (B : ℝ) ≤ Real.exp ((c / 2) * (n k : ℝ)) := by
      have hmul := (div_lt_iff₀ hc).1 (hN.trans_le hkN)
      have hlin := Real.add_one_le_exp ((c / 2) * (n k : ℝ))
      linarith only [hmul, hlin]
    have hC : (C : ℝ) ^ m k ≤ Real.exp ((c / 2) * (n k : ℝ)) := by
      calc
        (C : ℝ) ^ m k ≤ Real.exp ((c / 2) * (D : ℝ)) ^ m k :=
          pow_le_pow_left₀ (Nat.cast_nonneg C) hbase _
        _ = Real.exp (((m k : ℕ) : ℝ) * ((c / 2) * (D : ℝ))) :=
          (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((c / 2) * (n k : ℝ)) := by
          have hdiv : ((m k : ℕ) : ℝ) * (D : ℝ) ≤ (n k : ℝ) := by
            exact_mod_cast (Nat.div_mul_le_self (n k) D)
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_le_mul_of_nonneg_left hdiv (half_pos hc).le]
    have hcap : (B : ℝ) * (C : ℝ) ^ m k ≤ Real.exp (c * (n k : ℝ)) := by
      calc
        _ ≤ Real.exp ((c / 2) * (n k : ℝ)) * Real.exp ((c / 2) * (n k : ℝ)) :=
          mul_le_mul hB hC (pow_nonneg (Nat.cast_nonneg C) _) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hcard : B * C ^ m k < (K k).card := by
      exact_mod_cast hcap.trans_lt (hsize k)
    obtain ⟨u, hu, v, hv, i, hin, hmi, hsep', huv⟩ :=
      late_pair g ε r orbitCode nearCode horbit hnear (K k) hcard (hsep k)
    exact ⟨((u, v), i), (memP _ _).2 ⟨⟨⟨hu, hv⟩, hin⟩, ⟨hm.trans hmi, hmi⟩, hsep'⟩, huv⟩
  have hnpos (k : ℕ) : 1 ≤ n k := by
    have hlt : (1 : ℝ) < ((K k).card : ℝ) :=
      (Real.one_le_exp (by positivity)).trans_lt (hsize k)
    have hcard : 1 < (K k).card := by exact_mod_cast hlt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 hcard
    obtain ⟨i, hi, _⟩ := hsep k u hu v hv huv
    omega
  -- Shift one late-separating pair to obtain a time-one witness for the initial indices.
  obtain ⟨k₀, p₀, hp₀, _⟩ := (hgood 1 zero_lt_one).exists
  have hp₀pos := ((memP _ _).1 hp₀).2.1.1
  have hp₀sep := ((memP _ _).1 hp₀).2.2
  let q : (X × X) × ℕ :=
    ((g^[p₀.2 - 1] p₀.1.1, g^[p₀.2 - 1] p₀.1.2), 1)
  have hq : separated q := by
    have hs : (p₀.2 - 1).succ = p₀.2 := by omega
    simpa only [separated, q, Function.iterate_one, ← Function.iterate_succ_apply', hs] using hp₀sep
  have hselect (k : ℕ) : ∃ p : (X × X) × ℕ,
      (1 ≤ p.2 ∧ p.2 ≤ n k ∧ separated p) ∧
      ∀ q' ∈ P k, m k ≤ p.2 ∧ initial p ≤ initial q' := by
    by_cases hP : (P k).Nonempty
    · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (P k) initial hP
      obtain ⟨⟨_, hi⟩, ⟨hp1, hpm⟩, hps⟩ := (memP _ _).1 hp
      exact ⟨p, ⟨hp1, hi.le, hps⟩, fun q' hq' => ⟨hpm, hmin q' hq'⟩⟩
    · exact ⟨q, ⟨le_rfl, hnpos k, hq⟩, fun q' hq' => (hP ⟨q', hq'⟩).elim⟩
  choose p hp hmin using hselect
  have htend : Tendsto (fun k => initial (p k)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [hgood r hr] with k hk
    obtain ⟨q', hq', hclose⟩ := hk
    have hnonneg : 0 ≤ initial (p k) := dist_nonneg
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using
      ((hmin k q' hq').2.trans_lt hclose)
  refine ⟨fun k => (p k).1.1, fun k => (p k).1.2, fun k => (p k).2,
    fun k => initial (p k) + 1 / ((k : ℝ) + 1), ?_, ?_, ?_⟩
  · simpa only [add_zero] using htend.add tendsto_one_div_add_atTop_nhds_zero_nat
  · intro k
    obtain ⟨ht, htn, hs⟩ := hp k
    refine ⟨?_, ht, htn, hs, lt_add_of_pos_right _ (by positivity)⟩
    intro he
    have hzero : ε < 0 := by simpa [separated, he] using hs
    exact hε.not_gt hzero
  · refine ⟨1 / (2 * (D : ℝ)), by positivity, ?_⟩
    filter_upwards [hgood 1 zero_lt_one, hn.eventually (eventually_ge_atTop (2 * D))] with k hk hg
    obtain ⟨q', hq', _⟩ := hk
    have hmp : ((m k : ℕ) : ℝ) ≤ ((p k).2 : ℝ) := by exact_mod_cast (hmin k q' hq').1
    have hfrac := (div_lower hD hg).trans hmp
    simpa only [div_eq_mul_inv, one_mul, mul_comm ((2 * (D : ℝ))⁻¹)] using hfrac

end OMA.P_mo_469694

theorem OMA.solution : type_of% @OMA.S_mo_469694.main := by
  intro X _ _ g _ ε c hε hc n hn K hsize hsep
  exact OMA.P_mo_469694.find_pairs g ε c hε hc n hn K hsize hsep
