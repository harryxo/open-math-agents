import OMAStatements.S_mo_85054
import Mathlib

namespace OMA.P_mo_85054

open SimpleGraph

private noncomputable def coloringsOfLeaf {V : Type} {G : SimpleGraph V}
    {v u : V} (hvu : G.Adj v u) (hu : ∀ w, G.Adj v w → w = u) :
    (G.induce ({v}ᶜ : Set V)).Coloring (Fin 4) × Fin 3 ≃ G.Coloring (Fin 4) := by
  classical
  let S : Set V := {v}ᶜ
  let neighbor : S := ⟨u, hvu.ne.symm⟩
  let restrict (c : G.Coloring (Fin 4)) : (G.induce S).Coloring (Fin 4) :=
    Coloring.mk (fun x => c x) (fun h => c.valid h)
  let extend (d : (G.induce S).Coloring (Fin 4))
      (a : {c : Fin 4 // c ≠ d neighbor}) : G.Coloring (Fin 4) := by
    let f (x : V) : Fin 4 := if hx : x = v then a.val else d ⟨x, hx⟩
    refine Coloring.mk f ?_
    intro x y hxy
    by_cases hx : x = v
    · subst x
      obtain rfl := hu y hxy
      simpa [f, hvu.ne.symm, neighbor] using a.property
    · by_cases hy : y = v
      · subst y
        obtain rfl := hu x hxy.symm
        simpa [f, hvu.ne.symm, neighbor] using Ne.symm a.property
      · simpa [f, hx, hy] using
          (d.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy)
  have restrict_extend (d : (G.induce S).Coloring (Fin 4))
      (a : {c : Fin 4 // c ≠ d neighbor}) : restrict (extend d a) = d := by
    apply RelHom.ext
    intro x
    have hx : (x : V) ≠ v := x.property
    change (if h : (x : V) = v then a.val else d ⟨x, h⟩) = d x
    simp [hx]
  have extend_at_leaf (d : (G.induce S).Coloring (Fin 4))
      (a : {c : Fin 4 // c ≠ d neighbor}) : extend d a v = a.val := by
    change (if h : v = v then a.val else d ⟨v, h⟩) = a.val
    simp
  let decode (p : (G.induce S).Coloring (Fin 4) × Fin 3) :=
    extend p.1 (finSuccAboveEquiv (p.1 neighbor) p.2)
  refine Equiv.ofBijective decode ⟨?_, ?_⟩
  · rintro ⟨d, i⟩ ⟨e, j⟩ h
    change extend d (finSuccAboveEquiv (d neighbor) i) =
      extend e (finSuccAboveEquiv (e neighbor) j) at h
    have hde : d = e := by simpa only [restrict_extend] using congrArg restrict h
    subst e
    congr 1
    apply (finSuccAboveEquiv (d neighbor)).injective
    apply Subtype.ext
    simpa only [extend_at_leaf] using congrArg (fun c : G.Coloring (Fin 4) => c v) h
  · intro c
    let a : {b : Fin 4 // b ≠ restrict c neighbor} := ⟨c v, c.valid hvu⟩
    refine ⟨⟨restrict c, (finSuccAboveEquiv (restrict c neighbor)).symm a⟩, ?_⟩
    change extend (restrict c)
      (finSuccAboveEquiv (restrict c neighbor) ((finSuccAboveEquiv _).symm a)) = c
    rw [Equiv.apply_symm_apply]
    apply RelHom.ext
    intro x
    change (if h : x = v then c v else c x) = c x
    by_cases hx : x = v
    · simp [hx]
    · simp [hx]

private theorem cardColoringsOfTree (n : ℕ) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nat.card V = n → G.IsTree →
      Nat.card (G.Coloring (Fin 4)) = 4 * 3 ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V instV G hcard hG
    classical
    letI : Nonempty V := hG.connected.nonempty
    have hV : Fintype.card V = n := by
      simpa only [Nat.card_eq_fintype_card] using hcard
    have hn : 0 < n := by
      rw [← hV]
      exact Fintype.card_pos
    by_cases hsmall : n ≤ 1
    · have hn1 : n = 1 := by omega
      letI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp
        (by simpa only [hV] using hsmall)
      let v : V := Classical.choice inferInstance
      let e : G.Coloring (Fin 4) ≃ Fin 4 :=
        { toFun := fun c => c v
          invFun := fun a => Coloring.mk (fun _ => a) (fun h => (h.ne (Subsingleton.elim _ _)).elim)
          left_inv := fun c => RelHom.ext (fun x => congrArg c (Subsingleton.elim v x))
          right_inv := fun _ => rfl }
      simpa [hn1] using Nat.card_congr e
    · letI : Nontrivial V := not_subsingleton_iff_nontrivial.mp fun h =>
        hsmall (by simpa only [hV] using Fintype.card_le_one_iff_subsingleton.mpr h)
      obtain ⟨v, hv⟩ := hG.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, hvu, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      let S : Set V := {v}ᶜ
      have hS : Nat.card S = n - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_compl_set,
          ← Nat.card_eq_fintype_card, hcard]
        simp
      have hT : (G.induce S).IsTree :=
        ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hv, hG.isAcyclic.induce S⟩
      have hc := ih (n - 1) (by omega) S (G.induce S) hS hT
      calc
        Nat.card (G.Coloring (Fin 4)) =
            Nat.card ((G.induce S).Coloring (Fin 4) × Fin 3) :=
          Nat.card_congr (coloringsOfLeaf hvu hu).symm
        _ = 4 * 3 ^ (n - 1) := by
          rw [Nat.card_prod, Nat.card_fin, hc, Nat.mul_assoc, ← pow_succ]
          congr 2
          omega

end OMA.P_mo_85054

theorem OMA.solution : type_of% @OMA.S_mo_85054.main := by
  intro n hn
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨G, _, hG⟩ := (SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin n)).Connected).exists_isTree_le
  refine ⟨⟨G, hG, (OMA.P_mo_85054.cardColoringsOfTree n _ G (Nat.card_fin n) hG).symm⟩, ?_⟩
  rintro k ⟨T, hT, rfl⟩
  exact (OMA.P_mo_85054.cardColoringsOfTree n _ T (Nat.card_fin n) hT).le
