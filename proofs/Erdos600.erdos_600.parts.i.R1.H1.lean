import OMAReductions.R_Erdos600_erdos_600_parts_i_R1
import Mathlib

open Filter
open scoped Classical

namespace OMAE600

variable {n : ℕ}

/-- Every edge has between one and `r - 1` common neighbours. -/
def P (r : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v : Fin n, G.Adj u v →
    1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card ∧
    (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card < r

section Gen
variable {α : Type*} [Fintype α]

lemma tri_mem (G : SimpleGraph α) {u v w : α} (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : G.Adj v w) :
    ({u, v, w} : Finset (α)) ∈ G.cliqueFinset 3 ∧
      (s(u, v) : Sym2 (α)).toFinset ⊆ {u, v, w} := by
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
    exact ⟨huv, huw, hvw⟩
  · intro x hx
    simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> simp

lemma third (G : SimpleGraph α) {u v : α} (huv : u ≠ v) {t : Finset (α)}
    (ht : t ∈ G.cliqueFinset 3) (hs : (s(u, v) : Sym2 (α)).toFinset ⊆ t) :
    ∃ w, G.Adj u w ∧ G.Adj v w ∧ t = {u, v, w} := by
  rw [SimpleGraph.mem_cliqueFinset_iff] at ht
  have hu : u ∈ t := hs (by simp)
  have hv : v ∈ t := hs (by simp)
  have hcard : t.card = 3 := ht.card_eq
  have hsub : ({u, v} : Finset (α)) ⊆ t := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hc2 : ({u, v} : Finset (α)).card = 2 := Finset.card_pair huv
  have hdiff : (t \ {u, v}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff
  have hwt : w ∈ t \ {u, v} := by rw [hw]; simp
  rw [Finset.mem_sdiff] at hwt
  have hwu : w ≠ u := by intro h; apply hwt.2; simp [h]
  have hwv : w ≠ v := by intro h; apply hwt.2; simp [h]
  refine ⟨w, ht.isClique hu hwt.1 hwu.symm, ht.isClique hv hwt.1 hwv.symm, ?_⟩
  have := Finset.sdiff_union_of_subset hsub
  rw [hw] at this
  rw [← this]
  ext x; simp; tauto

lemma tri_le_cn (G : SimpleGraph α) {u v : α} (huv : G.Adj u v) :
    (G.trianglesContaining s(u, v)).card ≤
      (Finset.univ.filter fun w : α => G.Adj u w ∧ G.Adj v w).card := by
  have hsub : G.trianglesContaining s(u, v) ⊆
      (Finset.univ.filter fun w : α => G.Adj u w ∧ G.Adj v w).image
        (fun w => ({u, v, w} : Finset (α))) := by
    intro t ht
    unfold SimpleGraph.trianglesContaining at ht
    rw [Finset.mem_filter] at ht
    obtain ⟨w, hw1, hw2, rfl⟩ := third G huv.ne ht.1 ht.2
    exact Finset.mem_image.mpr ⟨w, by simp [hw1, hw2], rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma cn_le_tri (G : SimpleGraph α) {u v : α} (huv : G.Adj u v) :
    (Finset.univ.filter fun w : α => G.Adj u w ∧ G.Adj v w).card ≤
      (G.trianglesContaining s(u, v)).card := by
  apply Finset.card_le_card_of_injOn (fun w => ({u, v, w} : Finset (α)))
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
    unfold SimpleGraph.trianglesContaining
    rw [Finset.mem_coe, Finset.mem_filter]
    exact tri_mem G huv hw.1 hw.2
  · intro w1 hw1 w2 hw2 heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw1 hw2
    have h1 : w1 ∈ ({u, v, w2} : Finset (α)) := by
      have : w1 ∈ ({u, v, w1} : Finset (α)) := by simp
      simpa [heq] using this
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h | h
    · exact absurd h (hw1.1.ne.symm)
    · exact absurd h (hw1.2.ne.symm)
    · exact h

lemma cn_of_nonempty (G : SimpleGraph α) {u v : α} (huv : G.Adj u v)
    (h : (G.trianglesContaining s(u, v)).Nonempty) : ∃ w, G.Adj u w ∧ G.Adj v w := by
  obtain ⟨t, ht⟩ := h
  unfold SimpleGraph.trianglesContaining at ht
  rw [Finset.mem_filter] at ht
  obtain ⟨w, hw1, hw2, -⟩ := third G huv.ne ht.1 ht.2
  exact ⟨w, hw1, hw2⟩

end Gen

lemma edge_iff (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ G.edgeFinset ↔ ∃ u v, G.Adj u v ∧ e = s(u, v) := by
  induction e using Sym2.ind with
  | h u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · intro h; exact ⟨u, v, h, rfl⟩
    · rintro ⟨a, b, hab, he⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm

/-- A graph with property `P r` refutes `Erdos600Prop n e r` for every `e` up to its edge count. -/
lemma not_prop {r e : ℕ} (G : SimpleGraph (Fin n)) (hG : P r G) (he : e ≤ G.edgeFinset.card) :
    ¬ Erdos600.Erdos600Prop n e r := by
  intro hp
  obtain ⟨uv, huv, hr⟩ := hp G he (by
    intro uv huv
    obtain ⟨u, v, hadj, rfl⟩ := (edge_iff G uv).mp huv
    have h1 := (hG u v hadj).1
    have := cn_le_tri G hadj
    exact Finset.card_pos.mp (by omega))
  obtain ⟨u, v, hadj, rfl⟩ := (edge_iff G uv).mp huv
  have h2 := (hG u v hadj).2
  have := tri_le_cn G hadj
  omega

lemma prop_big (r : ℕ) : Erdos600.Erdos600Prop n (Fintype.card (Sym2 (Fin n)) + 1) r := by
  intro G hG
  have := Finset.card_le_univ G.edgeFinset
  omega

lemma set_nonempty (r : ℕ) : {e : ℕ | Erdos600.Erdos600Prop n e r}.Nonempty :=
  ⟨_, prop_big r⟩

lemma prop_eF (r : ℕ) : Erdos600.Erdos600Prop n (Erdos600.eFunction n r) r :=
  Nat.sInf_mem (set_nonempty r)

lemma lt_eF {r : ℕ} (G : SimpleGraph (Fin n)) (hG : P r G) :
    G.edgeFinset.card < Erdos600.eFunction n r := by
  by_contra h
  push_neg at h
  exact not_prop G hG h (prop_eF r)

lemma eF_pos (r : ℕ) : 1 ≤ Erdos600.eFunction n r := by
  by_contra h
  push_neg at h
  have h0 : Erdos600.eFunction n r = 0 := by omega
  have := prop_eF (n := n) r
  rw [h0] at this
  obtain ⟨uv, huv, _⟩ := this ⊥ (by simp) (by simp)
  simp at huv

lemma witness (r : ℕ) : ∃ G : SimpleGraph (Fin n), P r G ∧
    Erdos600.eFunction n r - 1 ≤ G.edgeFinset.card := by
  have hpos := eF_pos (n := n) r
  have hlt : Erdos600.eFunction n r - 1 < sInf {e : ℕ | Erdos600.Erdos600Prop n e r} := by
    show _ < Erdos600.eFunction n r
    omega
  have hnot : ¬ Erdos600.Erdos600Prop n (Erdos600.eFunction n r - 1) r :=
    Nat.notMem_of_lt_sInf hlt
  unfold Erdos600.Erdos600Prop at hnot
  push_neg at hnot
  obtain ⟨G, hcard, htri, hlt⟩ := hnot
  refine ⟨G, ?_, hcard⟩
  intro u v hadj
  have hmem : s(u, v) ∈ G.edgeFinset := (edge_iff G _).mpr ⟨u, v, hadj, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw1, hw2⟩ := cn_of_nonempty G hadj (htri _ hmem)
    exact Finset.card_pos.mpr ⟨w, by simp [hw1, hw2]⟩
  · exact lt_of_le_of_lt (cn_le_tri G hadj) (hlt _ hmem)

end OMAE600

theorem OMA.solution : OMA.R_Erdos600_erdos_600_parts_i_R1.H1 := by
  intro h r hr
  rw [tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := h r ⌈b⌉₊ hr
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨G, hG, hGc⟩ := OMAE600.witness (n := n) r
  obtain ⟨H, hHc, hH⟩ := hN n hn (Erdos600.eFunction n r - 1) ⟨G, hGc, hG⟩
  have hlt := OMAE600.lt_eF H (r := r + 1) hH
  have hpos := OMAE600.eF_pos (n := n) r
  have hnat : Erdos600.eFunction n r + ⌈b⌉₊ ≤ Erdos600.eFunction n (r + 1) := by omega
  have hreal : (Erdos600.eFunction n r : ℝ) + (⌈b⌉₊ : ℝ) ≤ (Erdos600.eFunction n (r + 1) : ℝ) := by
    exact_mod_cast hnat
  have hb : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
  linarith
