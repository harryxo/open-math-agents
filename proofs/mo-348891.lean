import OMAStatements.S_mo_348891
import Mathlib

namespace OMA.P_mo_348891

open SimpleGraph OMA.S_mo_348891

private theorem reconstruct {n : ℕ} {G H : SimpleGraph (Fin n)} {queried : Finset (Fin n)}
    (hcard : n - 1 ≤ queried.card) (hrows : AgreeOnRows G H queried) : G = H := by
  have hcompl : queriedᶜ.card ≤ 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  ext u v
  by_cases huv : u = v
  · subst v
    simp
  have hqueried : u ∈ queried ∨ v ∈ queried := by
    by_contra h
    obtain ⟨hu, hv⟩ := not_or.mp h
    have htwo : 1 < queriedᶜ.card := Finset.one_lt_card_iff.2
      ⟨u, v, Finset.mem_compl.2 hu, Finset.mem_compl.2 hv, huv⟩
    omega
  have hdist : G.dist u v = H.dist u v := by
    rcases hqueried with hu | hv
    · exact hrows u hu v
    · rw [SimpleGraph.dist_comm (G := G), SimpleGraph.dist_comm (G := H)]
      exact hrows v hv u
  rw [← SimpleGraph.dist_eq_one_iff_adj (G := G),
    ← SimpleGraph.dist_eq_one_iff_adj (G := H), hdist]

private theorem indistinguishable {n : ℕ} {queried : Finset (Fin n)}
    (hn : 3 ≤ n) (hcard : queried.card ≤ n - 2) :
    ∃ H : SimpleGraph (Fin n), H.Connected ∧ H ≠ ⊤ ∧ AgreeOnRows ⊤ H queried := by
  have hcompl : 1 < queriedᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.1 hcompl
  have hpair : ({a, b} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_pair_eq_two_iff.2 hab, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair
  have hca : c ≠ a := fun h => hc (by simp [h])
  have hcb : c ≠ b := fun h => hc (by simp [h])
  let H : SimpleGraph (Fin n) := (SimpleGraph.edge a b)ᶜ
  have hadj {u v : Fin n} (hua : u ≠ a) (hub : u ≠ b) (huv : u ≠ v) : H.Adj u v := by
    exact (SimpleGraph.compl_adj _ _ _).2 ⟨huv, by simp [SimpleGraph.edge_adj, hua, hub]⟩
  have hconnected : H.Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable H).2 ⟨c, ?_⟩
    intro v
    by_cases hcv : c = v
    · subst v
      exact SimpleGraph.Reachable.rfl
    · exact (hadj hca hcb hcv).reachable
  have hmissing : ¬ H.Adj a b := by
    simp [H, SimpleGraph.edge_adj, hab]
  refine ⟨H, hconnected, ?_, ?_⟩
  · intro h
    apply hmissing
    rw [h]
    exact (SimpleGraph.top_adj a b).2 hab
  · intro u hu v
    by_cases huv : u = v
    · subst v
      simp
    have hua : u ≠ a := fun h => (Finset.mem_compl.1 ha) (h ▸ hu)
    have hub : u ≠ b := fun h => (Finset.mem_compl.1 hb) (h ▸ hu)
    have htop := SimpleGraph.dist_eq_one_iff_adj.2 ((SimpleGraph.top_adj u v).2 huv)
    have hH := SimpleGraph.dist_eq_one_iff_adj.2 (hadj hua hub huv)
    exact htop.trans hH.symm

end OMA.P_mo_348891

open OMA.P_mo_348891

theorem OMA.solution : type_of% @OMA.S_mo_348891.main := by
  constructor
  · intro n G H queried _ _ hcard hrows
    exact reconstruct hcard hrows
  · intro n queried hn hcard
    exact indistinguishable hn hcard
