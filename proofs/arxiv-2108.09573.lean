import OMAStatements.S_arxiv_2108_09573
import Mathlib

namespace OMA.P_arxiv_2108_09573

open scoped Sym2
open OMA.S_arxiv_2108_09573

private lemma edgeDist_eq_zero_iff_mem {n : ℕ} (G : SimpleGraph (Fin n))
    (hConnected : G.Connected) (v : Fin n) (e : Sym2 (Fin n)) :
    edgeDist G v e = 0 ↔ v ∈ e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    change min (G.dist v a) (G.dist v b) = (⊥ : ℕ) ↔ v ∈ s(a, b)
    rw [min_eq_bot]
    simp only [Nat.bot_eq_zero, hConnected.dist_eq_zero_iff, Sym2.mem_iff]

private lemma metricDim_le_order {n : ℕ} (G : SimpleGraph (Fin n))
    (hConnected : G.Connected) : metricDim G ≤ n := by
  apply Nat.sInf_le
  refine ⟨Finset.univ, by simp, ?_⟩
  intro u v h
  apply hConnected.dist_eq_zero_iff.mp
  simpa using (h u (Finset.mem_univ u)).symm

private lemma edgeMetricDim_le_order {n : ℕ} (G : SimpleGraph (Fin n))
    (hConnected : G.Connected) : edgeMetricDim G ≤ n := by
  apply Nat.sInf_le
  refine ⟨Finset.univ, by simp, ?_⟩
  intro e _ f _ h
  apply Sym2.ext
  intro v
  rw [← edgeDist_eq_zero_iff_mem G hConnected v e,
    ← edgeDist_eq_zero_iff_mem G hConnected v f, h v (Finset.mem_univ v)]

end OMA.P_arxiv_2108_09573

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_09573.main := by
  intro n G inst hConnected hMinDegree
  have hDegreeSum : 3 * n ≤ 2 * G.edgeFinset.card := by
    calc
      3 * n = ∑ _v : Fin n, (3 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ v, G.degree v := Finset.sum_le_sum fun v _ => hMinDegree v
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hBound : (n : ℤ) < 2 * S_arxiv_2108_09573.cycleRank G - 1 := by
    unfold S_arxiv_2108_09573.cycleRank
    omega
  have hVertices : (S_arxiv_2108_09573.metricDim G : ℤ) ≤ n := by
    exact_mod_cast P_arxiv_2108_09573.metricDim_le_order G hConnected
  have hEdges : (S_arxiv_2108_09573.edgeMetricDim G : ℤ) ≤ n := by
    exact_mod_cast P_arxiv_2108_09573.edgeMetricDim_le_order G hConnected
  exact ⟨hVertices.trans_lt hBound, hEdges.trans_lt hBound⟩
