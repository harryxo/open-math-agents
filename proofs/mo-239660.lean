import OMAStatements.S_mo_239660
import Mathlib

/-!
For three distinct vertices, ask that no vertex outside the triple be adjacent to two of them.
The witness is adapted from CBaquero's desk note. For one triple, a separate Bernoulli row is
tested at each outside vertex. For two triples with v vertices in their union, at least v
distinct pairs must be avoided. These estimates bound the two moments of the witness count.
-/

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace OMA.P_mo_239660

private instance {V : Type} [Finite V] : MeasurableSingletonClass (SimpleGraph V) where
  measurableSet_singleton G := by
    have h : SimpleGraph.edgeSet ⁻¹' ({G.edgeSet} : Set (Set (Sym2 V))) = {G} := by
      ext H
      exact SimpleGraph.edgeSet_injective.eq_iff
    rw [← h]
    exact (measurableSet_singleton _).preimage SimpleGraph.measurable_edgeSet

private noncomputable def coin (p : I) : Measure Prop := bernoulliMeasure True False p

private instance (p : I) : IsProbabilityMeasure (coin p) := by
  unfold coin
  infer_instance

private lemma infPi_pullback {A B : Type} (p : I) (e : A ↪ B)
    (μ : B → Measure Prop) [∀ b, IsProbabilityMeasure (μ b)]
    (h : ∀ a, μ (e a) = coin p) :
    (Measure.infinitePi μ).map (fun f a => f (e a)) =
      Measure.infinitePi (fun _ : A => coin p) := by
  let eq := Equiv.ofInjective e e.injective
  have heq : (fun (f : B → Prop) a => f (e a)) =
      (MeasurableEquiv.piCongrLeft (fun _ : Set.range e => Prop) eq).symm ∘
        (Set.range e).domRestrict := by
    rfl
  rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_map_restrict']
  have hμ : (fun b : Set.range e => μ b) = fun b => coin p := by
    funext b
    obtain ⟨a, ha⟩ := b.property
    exact ha ▸ h a
  rw [hμ]
  have he : ((MeasurableEquiv.piCongrLeft (fun _ : Set.range e => Prop) eq).symm :
      (Set.range e → Prop) → (A → Prop)) = MeasurableEquiv.piCongrLeft (fun _ : A => Prop) eq.symm := by
    funext f a
    change f (eq a) = _
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply eq.symm (β := fun _ : A => Prop) f (eq a)).symm
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : A => coin p) eq.symm

private lemma graph_project {A V : Type} [Fintype A] [Fintype V]
    (p : I) (e : A ↪ Sym2 V) (hd : ∀ a, ¬ (e a).IsDiag) :
    (SimpleGraph.binomialRandom V p).map (fun G a => e a ∈ G.edgeSet) =
      Measure.infinitePi (fun _ : A => coin p) := by
  rw [SimpleGraph.binomialRandom_eq_map, setBernoulli_eq_map,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun (G : SimpleGraph V) a => e a ∈ G.edgeSet) ∘
      SimpleGraph.fromEdgeSet ∘ (fun f : Sym2 V → Prop => {i | f i}) =
      fun f a => f (e a) := by
    funext f a
    apply propext
    simp [Function.comp_apply, SimpleGraph.edgeSet_fromEdgeSet, hd a]
  change Measure.map
      ((fun (G : SimpleGraph V) a => e a ∈ G.edgeSet) ∘
        SimpleGraph.fromEdgeSet ∘ (fun f : Sym2 V → Prop => {i | f i})) _ = _
  rw [hcomp]
  apply infPi_pullback
  intro a
  simp [coin, bernoulliMeasure_def, hd a]


open FirstOrder Filter OMA.S_mo_239660
open scoped Topology

private noncomputable def coinRows (p : I) (A : Type) : Measure (A → Prop) :=
  Measure.infinitePi (fun _ : A => coin p)

private instance (p : I) (A : Type) : IsProbabilityMeasure (coinRows p A) := by
  unfold coinRows
  infer_instance

private lemma trueBlock {A : Type} (p : I) (s : Finset A) :
    (coinRows p A).real {f | ∀ a ∈ s, f a} = (p : ℝ) ^ s.card := by
  have heq : {f : A → Prop | ∀ a ∈ s, f a} =
      (s : Set A).pi (fun _ => ({True} : Set Prop)) := by ext; simp
  rw [heq, coinRows, measureReal_def, Measure.infinitePi_pi _ (by simp)]
  simp [coin, bernoulliMeasure_def]

private lemma measureBonferroni {A ι : Type} [MeasurableSpace A] [DecidableEq ι]
    {μ : Measure A} [IsFiniteMeasure μ]
    (s : Finset ι) (E : ι → Set A) (hm : ∀ i, MeasurableSet (E i))
    : (∑ i ∈ s, μ.real (E i)) - (∑ i ∈ s, ∑ j ∈ s.erase i, μ.real (E i ∩ E j)) ≤
      μ.real (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.erase_insert hi, Finset.set_biUnion_insert]
    have hmono : ∑ j ∈ s, ∑ k ∈ s.erase j, μ.real (E j ∩ E k) ≤
        ∑ j ∈ s, ∑ k ∈ (insert i s).erase j, μ.real (E j ∩ E k) := by
      apply Finset.sum_le_sum
      intro j hj
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ (Finset.subset_insert _ _))
        (fun _ _ _ => measureReal_nonneg)
    have hinter : μ.real (E i ∩ ⋃ j ∈ s, E j) ≤ ∑ j ∈ s, μ.real (E i ∩ E j) := by
      rw [Set.inter_iUnion₂]
      exact measureReal_biUnion_finset_le s _
    have h2 := measureReal_union_add_inter' (μ := μ) (hm i) (t := ⋃ j ∈ s, E j) (by simp) (by simp)
    linarith

private lemma rowBounds {A : Type} [Fintype A] (p : I) (pairs : Finset (Finset A))
    (hsize : ∀ q ∈ pairs, q.card = 2) :
    1 - (pairs.card : ℝ) * (p : ℝ) ^ 2 ≤
      (coinRows p A).real {f | ∀ q ∈ pairs, ¬ (∀ a ∈ q, f a)} ∧
    (coinRows p A).real {f | ∀ q ∈ pairs, ¬ (∀ a ∈ q, f a)} ≤
      1 - (pairs.card : ℝ) * (p : ℝ) ^ 2 + (pairs.card : ℝ)^2 * (p : ℝ)^3 := by
  classical
  let E (q : Finset A) : Set (A → Prop) := {f | ∀ a ∈ q, f a}
  have hcomp : {f : A → Prop | ∀ q ∈ pairs, ¬ (∀ a ∈ q, f a)} =
      (⋃ q ∈ pairs, E q)ᶜ := by ext; simp [E]
  have hsum : ∑ q ∈ pairs, (coinRows p A).real (E q) = (pairs.card : ℝ) * (p : ℝ)^2 := by
    have hp q (hq : q ∈ pairs) : (coinRows p A).real (E q) = (p : ℝ)^2 := by
      exact (trueBlock p q).trans (by rw [hsize q hq])
    rw [Finset.sum_congr rfl hp, Finset.sum_const, nsmul_eq_mul]
  have hle := measureReal_biUnion_finset_le (μ := coinRows p A) pairs E
  have hge := measureBonferroni (μ := coinRows p A) pairs E (fun _ => MeasurableSet.of_discrete)
  rw [hsum] at hle hge
  have hpair q (hq : q ∈ pairs) r (hr : r ∈ pairs.erase q) :
      (coinRows p A).real (E q ∩ E r) ≤ (p : ℝ)^3 := by
    have hu : E q ∩ E r = E (q ∪ r) := by ext; simp [E, or_imp, forall_and]
    rw [hu, trueBlock]
    apply pow_le_pow_of_le_one p.2.1 p.2.2
    have hlt : q.card < (q ∪ r).card := by
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_subset_ne).mpr ⟨Finset.subset_union_left, ?_⟩
      intro he
      have hsub : r ⊆ q := he ▸ Finset.subset_union_right
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hsize _ hq, hsize _ (Finset.mem_of_mem_erase hr)])
      exact (Finset.ne_of_mem_erase hr) heq
    rw [hsize _ hq] at hlt
    omega
  have hdouble : ∑ q ∈ pairs, ∑ r ∈ pairs.erase q, (coinRows p A).real (E q ∩ E r) ≤
      (pairs.card : ℝ)^2 * (p : ℝ)^3 := by
    calc
      _ ≤ ∑ q ∈ pairs, ∑ _r ∈ pairs, (p : ℝ)^3 := by
        apply Finset.sum_le_sum
        intro q hq
        exact (Finset.sum_le_sum (hpair q hq)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => pow_nonneg p.2.1 _))
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]
  rw [hcomp, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  constructor <;> linarith

private def cutEdges {V : Type} [Fintype V] [DecidableEq V] (s : Finset V) :
    (↑(Finset.univ \ s) × ↑s) ↪ Sym2 V where
  toFun x := Sym2.mk x.1.val x.2.val
  inj' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Sym2.eq_iff] at h
    rcases h with h | h
    · exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · exact False.elim ((Finset.mem_sdiff.mp a.property).2 (h.1.symm ▸ d.property))

private lemma outsideProbability {V : Type} [Fintype V] [DecidableEq V] (p : I)
    (s : Finset V) (U : Set (↑s → Prop)) :
    (SimpleGraph.binomialRandom V p).real
        {G | ∀ w : ↑(Finset.univ \ s), (fun v : ↑s => G.Adj w.val v.val) ∈ U} =
      (coinRows p ↑s).real U ^ (Fintype.card V - s.card) := by
  let O := ↥(Finset.univ \ s)
  let W := ↥s
  let μ := SimpleGraph.binomialRandom V p
  let F (G : SimpleGraph V) (i : O × W) := (cutEdges s) i ∈ G.edgeSet
  have hdiag (i : O × W) : ¬ ((cutEdges s) i).IsDiag := by
    have hne : i.1.val ≠ i.2.val :=
      fun h => (Finset.mem_sdiff.mp i.1.property).2 (h.symm ▸ i.2.property)
    change ¬ (Sym2.mk i.1.val i.2.val).IsDiag
    simpa only [Sym2.mk_isDiag_iff] using hne
  have hF : μ.map F = Measure.infinitePi (fun _ : O × W => coin p) :=
    graph_project p (cutEdges s) hdiag
  let curry := MeasurableEquiv.curry O W Prop
  have hc : μ.map (curry ∘ F) = Measure.infinitePi (fun _ : O => coinRows p W) := by
    rw [← Measure.map_map curry.measurable (by dsimp [F]; fun_prop), hF]
    exact Measure.infinitePi_map_curry (fun (_ : O) (_ : W) => coin p)
  have hpre : (curry ∘ F) ⁻¹' (Set.univ.pi (fun _ : O => U)) =
      {G | ∀ w : O, (fun v : W => G.Adj w.val v.val) ∈ U} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_setOf_eq]
    change (∀ w : O, (fun v : W => Sym2.mk w.val v.val ∈ G.edgeSet) ∈ U) ↔ _
    simp only [SimpleGraph.mem_edgeSet]
  change μ.real _ = _
  rw [← hpre, measureReal_def, ← Measure.map_apply (by fun_prop) MeasurableSet.of_discrete, hc,
    Measure.infinitePi_pi_univ _ (fun _ => MeasurableSet.of_discrete)]
  simp [O, W, measureReal_def, Finset.card_sdiff]

private def rowGood {V : Type} (s : Finset V) (pairs : Finset (Finset (↑s))) :
    Set (↑s → Prop) := {f | ∀ q ∈ pairs, ¬ (∀ a ∈ q, f a)}

private def graphGood {V : Type} [Fintype V] [DecidableEq V] (s : Finset V)
    (pairs : Finset (Finset (↑s))) : Set (SimpleGraph V) :=
  {G | ∀ w : ↑(Finset.univ \ s), (fun v : ↑s => G.Adj w.val v.val) ∈ rowGood s pairs}

private def vertices {n : ℕ} (t : Fin 3 ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.map t

@[simp] private lemma vertices_card {n : ℕ} (t : Fin 3 ↪ Fin n) : (vertices t).card = 3 := by
  simp [vertices]

private def witness {n : ℕ} (s : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {G | ∀ w ∉ s, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ (G.Adj w a ∧ G.Adj w b)}

private lemma witness_iff_graphGood {n : ℕ} (s : Finset (Fin n)) :
    witness s = graphGood s (Finset.univ.powersetCard 2) := by
  ext G
  constructor
  · intro hw w q hq h
    have hcard := (Finset.mem_powersetCard.mp hq).2
    obtain ⟨a, b, hab, habq⟩ := Finset.card_eq_two.mp hcard
    have hw' : w.val ∉ s := (Finset.mem_sdiff.mp w.property).2
    exact hw _ hw' _ a.property _ b.property (fun he => hab (Subtype.ext he))
      ⟨h a (by simp [habq]), h b (by simp [habq])⟩
  · intro hw w hws a ha b hb hab hadj
    let a' : ↥s := ⟨a, ha⟩
    let b' : ↥s := ⟨b, hb⟩
    have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
    have hq : ({a', b'} : Finset (↑s)) ∈ Finset.univ.powersetCard 2 := by
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab'⟩
    exact hw ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hws⟩⟩ _ hq
      (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hadj.1
          · rw [Finset.mem_singleton] at hx
            subst x
            exact hadj.2)

private lemma triples_close {n : ℕ} (p : I) (t : Fin 3 ↪ Fin n)
    (h : 0 ≤ 1 - 3 * (p : ℝ)^2) :
    (1 - 3 * (p : ℝ)^2) ^ (n - 3) ≤
      (SimpleGraph.binomialRandom (Fin n) p).real (witness (vertices t)) ∧
    (SimpleGraph.binomialRandom (Fin n) p).real (witness (vertices t)) ≤
      (1 - 3 * (p : ℝ)^2 + 9 * (p : ℝ)^3) ^ (n - 3) := by
  rw [witness_iff_graphGood, graphGood, outsideProbability, Fintype.card_fin, vertices_card]
  have hP : ((Finset.univ : Finset (↑(vertices t))).powersetCard 2).card = 3 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, vertices_card]
    decide
  have hb := rowBounds p ((Finset.univ : Finset (↑(vertices t))).powersetCard 2)
    (fun _ h => (Finset.mem_powersetCard.mp h).2)
  rw [hP] at hb
  refine ⟨pow_le_pow_left₀ h (by exact_mod_cast hb.1) _, ?_⟩
  apply pow_le_pow_left₀ measureReal_nonneg
  simpa only [Nat.cast_ofNat, rowGood, show (3 : ℝ)^2 = 9 by norm_num] using hb.2

private lemma pairsEnough {A : Type} [DecidableEq A] (s t : Finset A)
    (hs : s.card = 3) (ht : t.card = 3) :
    (s ∪ t).card ≤ (s.powersetCard 2 ∪ t.powersetCard 2).card := by
  have heq : s.powersetCard 2 ∩ t.powersetCard 2 = (s ∩ t).powersetCard 2 := by
    ext q
    simp [Finset.subset_inter_iff]
    tauto
  have h := Finset.card_union_add_card_inter s t
  have h' := Finset.card_union_add_card_inter (s.powersetCard 2) (t.powersetCard 2)
  rw [hs, ht] at h
  rw [heq, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard, hs, ht] at h'
  norm_num at h'
  have hi : (s ∩ t).card ≤ 3 := hs ▸ Finset.card_le_card Finset.inter_subset_left
  have hchoose : (s ∩ t).card.choose 2 ≤ (s ∩ t).card := by
    generalize (s ∩ t).card = i at *
    interval_cases i <;> decide
  omega

private lemma pairProbability {n : ℕ} (p : I) (s t : Finset (Fin n))
    (hs : s.card = 3) (ht : t.card = 3) :
    (SimpleGraph.binomialRandom (Fin n) p).real (witness s ∩ witness t) ≤
      (1 - ((s ∪ t).card : ℝ) * (p : ℝ)^2 +
        ((s ∪ t).card : ℝ)^2 * (p : ℝ)^3) ^ (n - (s ∪ t).card) := by
  classical
  have hsubcard (v : Finset (Fin n)) (hv : v ⊆ s ∪ t) :
      (v.subtype (· ∈ s ∪ t)).card = v.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hv]
  let s' := s.subtype (· ∈ s ∪ t)
  let t' := t.subtype (· ∈ s ∪ t)
  have hss : s'.card = 3 := (hsubcard s Finset.subset_union_left).trans hs
  have htt : t'.card = 3 := (hsubcard t Finset.subset_union_right).trans ht
  have hunion : s' ∪ t' = Finset.univ := by
    ext a
    simp only [s', t', Finset.mem_union, Finset.mem_subtype, Finset.mem_univ, iff_true]
    exact Finset.mem_union.mp a.property
  have hlarge := pairsEnough s' t' hss htt
  rw [hunion, Finset.card_univ, Fintype.card_coe] at hlarge
  obtain ⟨D, hD, hDc⟩ := Finset.exists_subset_card_eq hlarge
  have hsize (q) (hq : q ∈ D) : q.card = 2 := by
    rcases Finset.mem_union.mp (hD hq) with h | h
    · exact (Finset.mem_powersetCard.mp h).2
    · exact (Finset.mem_powersetCard.mp h).2
  have hinc : witness s ∩ witness t ⊆ graphGood (s ∪ t) D := by
    rintro G ⟨H, K⟩ w q hq hbad
    have hw1 : w.val ∉ s := fun h => (Finset.mem_sdiff.mp w.property).2 (Finset.mem_union_left _ h)
    have hw2 : w.val ∉ t := fun h => (Finset.mem_sdiff.mp w.property).2 (Finset.mem_union_right _ h)
    obtain ⟨a, b, hab, habq⟩ := Finset.card_eq_two.mp (hsize q hq)
    have ha : a ∈ q := by simp [habq]
    have hb : b ∈ q := by simp [habq]
    have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    rcases Finset.mem_union.mp (hD hq) with h | h
    · exact H _ hw1 _ (Finset.mem_subtype.mp ((Finset.mem_powersetCard.mp h).1 ha))
        _ (Finset.mem_subtype.mp ((Finset.mem_powersetCard.mp h).1 hb)) hab' ⟨hbad a ha, hbad b hb⟩
    · exact K _ hw2 _ (Finset.mem_subtype.mp ((Finset.mem_powersetCard.mp h).1 ha))
        _ (Finset.mem_subtype.mp ((Finset.mem_powersetCard.mp h).1 hb)) hab' ⟨hbad a ha, hbad b hb⟩
  apply (measureReal_mono hinc).trans
  rw [graphGood, outsideProbability, Fintype.card_fin]
  apply pow_le_pow_left₀ measureReal_nonneg
  exact hDc ▸ (rowBounds p D hsize).2

private abbrev Triple (n : ℕ) := Fin 3 ↪ Fin n

private def joined {n : ℕ} (u : Triple n × Triple n) : Finset (Fin n) :=
  vertices u.1 ∪ vertices u.2

private lemma joined_card_le {n : ℕ} (u : Triple n × Triple n) : (joined u).card ≤ 6 := by
  simpa [joined] using Finset.card_union_le (vertices u.1) (vertices u.2)

private noncomputable def pairsOfSize (n v : ℕ) : Finset (Triple n × Triple n) :=
  Finset.univ.filter (fun u => (joined u).card = v)

private lemma pairsOfSize_card (n v : ℕ) (hv : v ≤ 6) :
    (pairsOfSize n v).card ≤ 6^6 * n^v := by
  classical
  let R := (Finset.univ : Finset (Fin n)).powersetCard v
  have hmaps : ∀ u ∈ pairsOfSize n v, joined u ∈ R := by
    intro u hu
    simpa [R, pairsOfSize] using hu
  suffices hfib : ∀ T ∈ R, ((pairsOfSize n v).filter (fun u => joined u = T)).card ≤ 6^6 by
    refine (Finset.card_le_mul_card_image_of_maps_to hmaps _ hfib).trans ?_
    rw [show R.card = n.choose v by simp [R, Finset.card_powersetCard] ]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
  intro T hT
  let D := (pairsOfSize n v).filter (fun u => joined u = T)
  have hmem (u : ↥D) (i : Fin 3) :
      u.val.1 i ∈ T ∧ u.val.2 i ∈ T := by
    have hu := (Finset.mem_filter.mp u.property).2
    rw [← hu]
    exact ⟨Finset.mem_union_left _ (by simp [vertices]),
      Finset.mem_union_right _ (by simp [vertices])⟩
  let f (u : ↥D) : (Fin 3 → ↥T) × (Fin 3 → ↥T) :=
    (fun i => ⟨u.val.1 i, (hmem u i).1⟩, fun i => ⟨u.val.2 i, (hmem u i).2⟩)
  have hfin := Fintype.card_le_of_injective f (by
    intro u w h
    apply Subtype.ext
    apply Prod.ext
    · apply Function.Embedding.ext
      intro i
      exact congrArg (fun x : (Fin 3 → ↥T) × (Fin 3 → ↥T) => (x.1 i).val) h
    · apply Function.Embedding.ext
      intro i
      exact congrArg (fun x : (Fin 3 → ↥T) × (Fin 3 → ↥T) => (x.2 i).val) h)
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    (Finset.mem_powersetCard.mp hT).2] at hfin
  calc
    D.card ≤ v^3 * v^3 := hfin
    _ = v^6 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hv _

private def hasWitness {n : ℕ} : Set (SimpleGraph (Fin n)) :=
  {G | ∃ t : Triple n, G ∈ witness (vertices t)}

open scoped Classical in
private noncomputable def countWitnesses {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ((Finset.univ.filter (fun t : Triple n => G ∈ witness (vertices t))).card : ℝ)

private lemma count_sum {n : ℕ} (G : SimpleGraph (Fin n)) :
    countWitnesses G = ∑ t : Triple n, (witness (vertices t)).indicator (fun _ => (1 : ℝ)) G := by
  classical
  rw [countWitnesses, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp [Set.indicator]

private lemma expectation1 {n : ℕ} (p : I) :
    ∫ G, countWitnesses G ∂SimpleGraph.binomialRandom (Fin n) p =
      ∑ t : Triple n, (SimpleGraph.binomialRandom (Fin n) p).real (witness (vertices t)) := by
  simp_rw [count_sum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_indicator_one MeasurableSet.of_discrete

private lemma expectation2 {n : ℕ} (p : I) :
    ∫ G, (countWitnesses G)^2 ∂SimpleGraph.binomialRandom (Fin n) p =
      ∑ u : Triple n × Triple n,
        (SimpleGraph.binomialRandom (Fin n) p).real
          (witness (vertices u.1) ∩ witness (vertices u.2)) := by
  classical
  have hpoint G : countWitnesses G ^ 2 =
      ∑ u : Triple n × Triple n,
        (witness (vertices u.1) ∩ witness (vertices u.2)).indicator (fun _ => (1 : ℝ)) G := by
    rw [pow_two, count_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases hu : G ∈ witness (vertices u) <;>
      by_cases hv : G ∈ witness (vertices v) <;> simp [Set.indicator_apply, hu, hv]
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_indicator_one MeasurableSet.of_discrete

private lemma witnessed_twice {n : ℕ} (G : SimpleGraph (Fin n)) (h : G ∈ hasWitness) :
    2 ≤ countWitnesses G := by
  classical
  obtain ⟨t, ht⟩ := h
  let swap := Equiv.swap (0 : Fin 3) 1
  let u := swap.toEmbedding.trans t
  have hueq : vertices u = vertices t := by
    ext j
    simp only [vertices, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨swap i, hi⟩
    · rintro ⟨i, hi⟩
      obtain ⟨k, hk⟩ := swap.surjective i
      refine ⟨k, ?_⟩
      change t (swap k) = j
      rwa [hk]
  have hne : t ≠ u := by
    intro he
    have hu : u 0 = t 1 := by simp [u, swap]
    have : t 0 = t 1 := (congrArg (fun v : Triple n => v 0) he).trans hu
    exact (by decide : (0 : Fin 3) ≠ 1) (t.injective this)
  have H : 1 < (Finset.univ.filter (fun v : Triple n => G ∈ witness (vertices v))).card :=
    Finset.one_lt_card_iff.mpr ⟨t, u, by simp [ht], by simp [hueq, ht], hne⟩
  change (2 : ℝ) ≤ ((Finset.univ.filter
    (fun v : Triple n => G ∈ witness (vertices v))).card : ℝ)
  exact_mod_cast (show 2 ≤ _ from H)

private lemma moments_control {n : ℕ} (p : I) {L U B M : ℝ} (hM : 0 < M)
    (hL : L ≤ ∫ G, countWitnesses G ∂SimpleGraph.binomialRandom (Fin n) p)
    (hU : (∫ G, countWitnesses G ∂SimpleGraph.binomialRandom (Fin n) p) ≤ U)
    (hB : (∫ G, (countWitnesses G)^2 ∂SimpleGraph.binomialRandom (Fin n) p) ≤ B) :
    (L - B / M) / M ≤ (SimpleGraph.binomialRandom (Fin n) p).real hasWitness ∧
    (SimpleGraph.binomialRandom (Fin n) p).real hasWitness ≤ U / 2 := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let X := @countWitnesses n
  let J : SimpleGraph (Fin n) → ℝ := hasWitness.indicator (fun _ => 1)
  have hJ : ∫ G, J G ∂μ = μ.real hasWitness := integral_indicator_one MeasurableSet.of_discrete
  have hup : ∫ G, 2 * J G ∂μ ≤ ∫ G, X G ∂μ := by
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro G
    by_cases hg : G ∈ hasWitness
    · simpa [J, hg, X] using witnessed_twice G hg
    · simp [J, hg, X, countWitnesses]
  rw [integral_const_mul, hJ] at hup
  have hlow : ∫ G, X G ∂μ ≤ ∫ G, M * J G + (X G)^2 / M ∂μ := by
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro G
    by_cases hg : G ∈ hasWitness
    · have hnonneg : 0 ≤ X G := by dsimp [X, countWitnesses]; positivity
      simp only [J, Set.indicator_of_mem hg]
      by_cases hm : X G ≤ M
      · have hnon : 0 ≤ (X G)^2 / M := by positivity
        linarith
      · have hdiv : X G ≤ (X G)^2 / M := (le_div_iff₀ hM).2 (by
          nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr (le_of_not_ge hm))])
        linarith
    · have hx : X G = 0 := by
        simp only [hasWitness, Set.mem_setOf_eq, not_exists] at hg
        simp [X, countWitnesses, hg]
      simp [J, hg, hx]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, hJ,
    integral_div] at hlow
  have h := le_trans hL hlow
  have hb := div_le_div_of_nonneg_right hB hM.le
  constructor
  · exact (div_le_iff₀ hM).mpr (by linarith)
  · linarith [hup.trans hU]
private noncomputable def pn (n : ℕ) := Real.sqrt (Real.log (n : ℝ) / n)

private lemma pn_nonneg (n : ℕ) : 0 ≤ pn n := Real.sqrt_nonneg _

private lemma pn_sq (n : ℕ) : pn n ^ 2 = Real.log (n : ℝ) / n := by
  apply Real.sq_sqrt
  cases n with
  | zero => simp
  | succ n =>
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)) (by positivity)

private lemma pn_le_one (n : ℕ) : pn n ≤ 1 := by
  apply Real.sqrt_le_one.mpr
  cases n with
  | zero => simp
  | succ n =>
    apply (div_le_one (by positivity)).mpr
    exact Real.log_le_self (by positivity)

private lemma pn_tendsto : Tendsto pn atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one] using h.comp tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ) / n)) atTop (𝓝 0)
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp ht

private lemma pn_cubed_tendsto : Tendsto (fun n : ℕ => (n : ℝ) * pn n ^ 3) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := 1 / 2) (3 / 2)
    (by norm_num)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rw [pn, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity), Real.div_rpow hl hn'.le]
  rw [show (1 / 2 : ℝ) * (3 : ℕ) = 3 / 2 by norm_num]
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hn', Real.rpow_one]
  field_simp

private lemma pn_fourth_tendsto : Tendsto (fun n : ℕ => (n : ℝ) * pn n ^ 4) atTop (𝓝 0) := by
  have h := pn_cubed_tendsto.mul pn_tendsto
  convert h using 1
  · ext n
    ring
  · norm_num

private lemma logError {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.log (1 + z) - z| ≤ 2 * z ^ 2 := by
  have hp : 0 < 1 + z := by linarith [(abs_le.mp hz).1]
  have hu := Real.log_le_sub_one_of_pos hp
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have hr : z - 2 * z ^ 2 ≤ 1 - (1 + z)⁻¹ := by
    rw [show 1 - (1 + z)⁻¹ = z / (1 + z) by field_simp; ring]
    apply (le_div_iff₀ hp).2
    nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1 + 2 * z by linarith [(abs_le.mp hz).1])]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg z]

private lemma normalized (r k : ℕ) (C : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)^r *
      (1 - (r : ℝ) * pn n ^ 2 + C * pn n ^ 3) ^ (n - k)) atTop (𝓝 1) := by
  let z (n : ℕ) := -(r : ℝ) * pn n ^ 2 + C * pn n ^ 3
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa [z] using ((pn_tendsto.pow 2).const_mul (-(r : ℝ))).add
      ((pn_tendsto.pow 3).const_mul C)
  have hsmall : ∀ᶠ n : ℕ in atTop, |z n| ≤ 1 / 2 := by
    have h := hz.abs
    exact h.eventually_le_const (by norm_num)
  have hbound (n : ℕ) : |z n| ≤ ((r : ℝ) + |C|) * pn n ^ 2 := by
    have hp := pn_nonneg n
    have hpc : pn n ^ 3 ≤ pn n ^ 2 := pow_le_pow_of_le_one hp (pn_le_one n) (by norm_num)
    calc
      _ ≤ |-(r : ℝ) * pn n ^ 2| + |C * pn n ^ 3| := abs_add_le _ _
      _ = (r : ℝ) * pn n ^ 2 + |C| * pn n ^ 3 := by
        simp [abs_mul, abs_pow, abs_of_nonneg hp]
      _ ≤ _ := by rw [add_mul]; gcongr
  have herr : Tendsto (fun n : ℕ => (n : ℝ) * (Real.log (1 + z n) - z n)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.2
    refine squeeze_zero'
      (g := fun n : ℕ => (2 * ((r : ℝ) + |C|)^2) * ((n : ℝ) * pn n ^ 4))
      (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
    · filter_upwards [hsmall] with n hn
      rw [Real.dist_eq, sub_zero, abs_mul, Nat.abs_cast]
      have hb := logError hn
      have hs : |z n| ^ 2 ≤ (((r : ℝ) + |C|) * pn n ^ 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hbound n) _
      rw [sq_abs] at hs
      calc
        _ ≤ (n : ℝ) * (2 * z n ^ 2) := by gcongr
        _ ≤ (n : ℝ) * (2 * (((r : ℝ) + |C|) * pn n ^ 2) ^ 2) := by gcongr
        _ = (2 * ((r : ℝ) + |C|)^2) * ((n : ℝ) * pn n ^ 4) := by ring
    · simpa using pn_fourth_tendsto.const_mul (2 * ((r : ℝ) + |C|)^2)
  have hlog : Tendsto (fun n => Real.log (1 + z n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => 1 + z n) atTop (𝓝 1) := by simpa using hz.const_add 1
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp ht
  have hrest : Tendsto (fun n : ℕ => C * ((n : ℝ) * pn n ^ 3) +
      (n : ℝ) * (Real.log (1 + z n) - z n) - (k : ℝ) * Real.log (1 + z n)) atTop (𝓝 0) := by
    simpa using ((pn_cubed_tendsto.const_mul C).add herr).sub (hlog.const_mul (k : ℝ))
  have hexp := (Real.continuous_exp.tendsto 0).comp hrest
  rw [Real.exp_zero] at hexp
  apply hexp.congr' 
  filter_upwards [hsmall, eventually_ge_atTop k, eventually_gt_atTop 0] with n hs hk hn
  have hp : 0 < 1 + z n := by linarith [(abs_le.mp hs).1]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcancel : (n : ℝ) * pn n ^ 2 = Real.log (n : ℝ) := by
    rw [pn_sq]
    field_simp
  change Real.exp (_ + _ - _) = _
  rw [show C * ((n : ℝ) * pn n ^ 3) + (n : ℝ) * (Real.log (1 + z n) - z n) -
      (k : ℝ) * Real.log (1 + z n) =
      (r : ℝ) * Real.log n + ((n - k : ℕ) : ℝ) * Real.log (1 + z n) by
    rw [Nat.cast_sub hk]
    dsimp [z]
    linear_combination (r : ℝ) * hcancel]
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hn', Real.exp_log hp]
  congr 1
  simp only [z]
  ring


private lemma triple_card (n : ℕ) :
    Fintype.card (Triple n) = (n - 2) * (n - 1) * n := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  simp [Nat.descFactorial_succ, Nat.mul_assoc]

private lemma firstBounds :
    ∀ᶠ n in atTop,
      (1 / 16 : ℝ) ≤ ∫ G, countWitnesses G ∂SimpleGraph.binomialRandom (Fin n) (edgeProbability n) ∧
      (∫ G, countWitnesses G ∂SimpleGraph.binomialRandom (Fin n) (edgeProbability n)) ≤ 3 / 2 := by
  have hlo := (normalized 3 3 0).eventually_const_le (show (1 / 2 : ℝ) < 1 by norm_num)
  have hhi := (normalized 3 3 9).eventually_le_const (show (1 : ℝ) < 3 / 2 by norm_num)
  have hpos := (pn_tendsto.pow 2).eventually_le_const (show (0 : ℝ)^2 < 1 / 3 by norm_num)
  filter_upwards [hlo, hhi, hpos, eventually_ge_atTop 4] with n hlo hhi hpos hn
  rw [expectation1]
  have hpn : (edgeProbability n : ℝ) = pn n := rfl
  have h0 : 0 ≤ 1 - 3 * (pn n)^2 := by linarith
  have hn₂ : (2 : ℕ) ≤ n := by omega
  have hn₁ : (1 : ℕ) ≤ n := by omega
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hcard : (Fintype.card (Triple n) : ℝ) = ((n:ℝ) - 2) * ((n:ℝ) - 1) * n := by
    rw [triple_card]
    push_cast [Nat.cast_sub hn₂, Nat.cast_sub hn₁] <;> rfl
  have hn2' : 0 ≤ (n : ℝ) - 2 := by linarith
  have hn1' : 0 ≤ (n : ℝ) - 1 := by linarith
  have hhalf : 0 ≤ (n : ℝ) / 2 := by positivity
  have hcard_lo : (n : ℝ)^3 / 8 ≤ (Fintype.card (Triple n) : ℝ) := by
    rw [hcard, show (n : ℝ)^3 / 8 = (n/2) * (n/2) * (n/2) by ring]
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) hhalf hn2')
      (by linarith) hhalf (mul_nonneg hn2' hn1')
  have hcard_hi : (Fintype.card (Triple n) : ℝ) ≤ (n : ℝ)^3 := by
    rw [hcard, pow_succ, pow_two]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (by linarith) hn1' (by positivity)) (by positivity)
  have hsingle (t : Triple n) := triples_close (edgeProbability n) t (by rwa [hpn])
  have hlo' : (1 / 2 : ℝ) ≤ (n : ℝ)^3 * (1 - 3 * pn n ^ 2) ^ (n - 3) := by
    simpa using hlo
  constructor
  · calc
      (1 / 16 : ℝ) ≤ ((n:ℝ)^3 / 8) * (1 - 3 * pn n ^ 2)^(n-3) := by
        rw [div_mul_eq_mul_div]
        linarith
      _ ≤ (Fintype.card (Triple n) : ℝ) * (1 - 3 * pn n ^ 2)^(n-3) :=
        mul_le_mul_of_nonneg_right hcard_lo (pow_nonneg h0 _)
      _ ≤ _ := by
        rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro t _
        simpa only [hpn] using (hsingle t).1
  · calc
      _ ≤ ∑ _t : Triple n, (1 - 3 * pn n ^ 2 + 9 * pn n ^ 3)^(n-3) := by
        apply Finset.sum_le_sum
        intro t _
        simpa only [hpn] using (hsingle t).2
      _ ≤ (n : ℝ)^3 * (1 - 3 * pn n ^ 2 + 9 * pn n ^ 3)^(n-3) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard_hi (pow_nonneg (add_nonneg h0 (mul_nonneg (by norm_num) (pow_nonneg (pn_nonneg n) _))) _)
      _ ≤ 3 / 2 := by simpa using hhi

private lemma secondBounds :
    ∀ᶠ n in atTop, (∫ G, (countWitnesses G)^2
        ∂SimpleGraph.binomialRandom (Fin n) (edgeProbability n)) ≤ 14 * 6^6 := by
  classical
  have hnorm : ∀ᶠ n : ℕ in atTop, ∀ v ∈ Finset.range 7, (n : ℝ)^v *
      (1 - (v : ℝ) * pn n ^ 2 + (v : ℝ)^2 * pn n ^ 3)^(n-v) ≤ 2 := by
    rw [eventually_all_finset]
    exact fun v _ => (normalized v v ((v : ℝ)^2)).eventually_le_const one_lt_two
  have hpos := (pn_tendsto.pow 2).eventually_le_const (show (0 : ℝ)^2 < 1 / 6 by norm_num)
  filter_upwards [hnorm, hpos] with n hnorm hpos
  rw [expectation2]
  let E (u : Triple n × Triple n) : ℝ :=
    (SimpleGraph.binomialRandom (Fin n) (edgeProbability n)).real
      (witness (vertices u.1) ∩ witness (vertices u.2))
  have hin (u : Triple n × Triple n) (_hu : u ∈ Finset.univ) :
      (joined u).card ∈ Finset.range 7 := Finset.mem_range.mpr (by have := joined_card_le u; omega)
  change (∑ u, E u) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hin E]
  calc
    _ ≤ ∑ _v ∈ Finset.range 7, (2 * 6^6 : ℝ) := by
      apply Finset.sum_le_sum
      intro v hv
      let B := (1 - (v : ℝ) * pn n ^ 2 + (v : ℝ)^2 * pn n ^ 3)^(n-v)
      have hv' : v ≤ 6 := by
        have := Finset.mem_range.mp hv
        omega
      have hvR : (v : ℝ) ≤ 6 := by exact_mod_cast hv'
      have hvp : (v : ℝ) * pn n ^ 2 ≤ 1 := by
        calc
          _ ≤ 6 * pn n ^ 2 := mul_le_mul_of_nonneg_right hvR (sq_nonneg _)
          _ ≤ 1 := by linarith
      have hB : 0 ≤ B := pow_nonneg
        (add_nonneg (sub_nonneg.mpr hvp) (mul_nonneg (sq_nonneg _) (pow_nonneg (pn_nonneg n) _))) _
      change (∑ u ∈ pairsOfSize n v, E u) ≤ _
      calc
        _ ≤ ∑ _u ∈ pairsOfSize n v, B := by
          apply Finset.sum_le_sum
          intro u hu
          have huv := (Finset.mem_filter.mp hu).2
          have hp := pairProbability (edgeProbability n) (vertices u.1) (vertices u.2)
            (vertices_card _) (vertices_card _)
          change E u ≤ (1 - ((joined u).card : ℝ) * pn n ^ 2 +
            ((joined u).card : ℝ)^2 * pn n ^ 3) ^ (n - (joined u).card) at hp
          rwa [huv] at hp
        _ ≤ ((6^6 : ℝ) * (n:ℝ)^v) * B := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hB
          exact_mod_cast pairsOfSize_card n v hv'
        _ ≤ 2 * 6^6 := by
          rw [mul_assoc, mul_comm (2 : ℝ)]
          apply mul_le_mul_of_nonneg_left (hnorm v hv) (by positivity)
    _ = _ := by norm_num

private def eqTerm {k : ℕ} (i j : Fin k) : Language.graph.BoundedFormula Empty k :=
  Language.Term.bdEqual (.var (.inr i)) (.var (.inr j))

private def adjTerm {k : ℕ} (i j : Fin k) : Language.graph.BoundedFormula Empty k :=
  .rel Language.adj ![.var (.inr i), .var (.inr j)]

private def sentence : Language.graph.Sentence :=
  ((eqTerm 0 1).not ⊓ (eqTerm 0 2).not ⊓ (eqTerm 1 2).not ⊓
    (((eqTerm (k := 4) 3 0).not ⊓ (eqTerm 3 1).not ⊓ (eqTerm 3 2).not).imp
      ((adjTerm 3 0 ⊓ adjTerm 3 1).not ⊓ (adjTerm 3 0 ⊓ adjTerm 3 2).not ⊓
        (adjTerm 3 1 ⊓ adjTerm 3 2).not)).all).ex.ex.ex

private lemma vertices_members {n : ℕ} (t : Triple n) (x : Fin n) :
    x ∈ vertices t ↔ x = t 0 ∨ x = t 1 ∨ x = t 2 := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    fin_cases i <;> simp_all [eq_comm]
  · rintro (rfl | rfl | rfl) <;> simp [vertices]

private lemma realizes {n : ℕ} (G : SimpleGraph (Fin n)) :
    models sentence G ↔ G ∈ hasWitness := by
  letI := G.structure
  change (sentence.Realize (Fin n)) ↔ _
  simp only [Language.Sentence.Realize, Language.Formula.Realize, sentence,
    Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_all,
    Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_not,
    Language.BoundedFormula.realize_imp, eqTerm, adjTerm, Language.BoundedFormula.realize_bdEqual,
    Language.Term.realize_var, Sum.elim_inr]
  change (∃ a b c : Fin n, ((a ≠ b ∧ a ≠ c) ∧ b ≠ c) ∧
    ∀ z, ((z ≠ a ∧ z ≠ b) ∧ z ≠ c) →
      (¬ (G.Adj z a ∧ G.Adj z b) ∧ ¬ (G.Adj z a ∧ G.Adj z c)) ∧
        ¬ (G.Adj z b ∧ G.Adj z c)) ↔ _
  constructor
  · rintro ⟨a, b, c, ⟨⟨hab, hac⟩, hbc⟩, h⟩
    let t : Triple n := ⟨![a,b,c], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩
    refine ⟨t, ?_⟩
    intro z hz x hx y hy hxy
    simp only [vertices_members, t, not_or] at hz hx hy
    have hp := h z (by tauto)
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> tauto
  · rintro ⟨t, h⟩
    have hd {i j : Fin 3} (h : i ≠ j) : t i ≠ t j := fun he => h (t.injective he)
    refine ⟨t 0, t 1, t 2, ⟨⟨hd (by decide), hd (by decide)⟩, hd (by decide)⟩, ?_⟩
    intro z hz
    have hz' : z ∉ vertices t := by simp only [vertices_members, not_or]; tauto
    have hm (i : Fin 3) : t i ∈ vertices t := by simp [vertices]
    exact ⟨⟨h z hz' _ (hm 0) _ (hm 1) (hd (by decide)),
      h z hz' _ (hm 0) _ (hm 2) (hd (by decide))⟩,
      h z hz' _ (hm 1) _ (hm 2) (hd (by decide))⟩

private lemma probBounds :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ sentenceProbability sentence n ∧ sentenceProbability sentence n ≤ 3 / 4 := by
  let M : ℝ := 32 * (14 * 6^6)
  let c : ℝ := (1 / 16 - (14 * 6^6) / M) / M
  refine ⟨c, by norm_num [c, M], ?_⟩
  filter_upwards [firstBounds, secondBounds] with n hn h2
  have h := moments_control (edgeProbability n) (M := M) (by norm_num [M]) hn.1 hn.2 h2
  have he : {G : SimpleGraph (Fin n) | models sentence G} = hasWitness := Set.ext realizes
  rw [sentenceProbability, he, ← measureReal_def]
  exact ⟨h.1, by linarith [h.2]⟩

end OMA.P_mo_239660

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239660.main) := by
  intro h
  obtain ⟨c, hc, hb⟩ := OMA.P_mo_239660.probBounds
  rcases h OMA.P_mo_239660.sentence with hzero | hone
  · exact (not_le_of_gt hc) (ge_of_tendsto hzero (hb.mono fun _ h => h.1))
  · have hbad : (1 : ℝ) ≤ 3 / 4 := le_of_tendsto hone (hb.mono fun _ h => h.2)
    norm_num at hbad
