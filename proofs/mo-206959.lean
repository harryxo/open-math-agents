import OMAStatements.S_mo_206959
import Mathlib

open OMA.S_mo_206959 Polynomial

namespace OMA.P_mo_206959

private theorem grid_strictMono {n : ℕ} (hn : 0 < n) : StrictMono (@grid n) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  have hcast : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij'
  have hsum : (i.val : ℝ) + 1 < (j.val : ℝ) + 1 := by linarith
  exact div_lt_div_of_pos_right hsum (by exact_mod_cast hn)

-- First interpolate in the first variable at each value of the second variable.
-- The resulting coefficient polynomials can then be interpolated in turn.
private theorem eq_of_grid {n : ℕ} (hn : 0 < n) {p q : Polynomial (Polynomial ℝ)}
    (hp : Admissible n p) (hq : Admissible n q)
    (h : ∀ i j : Fin n, evaluate p (grid i) (grid j) = evaluate q (grid i) (grid j)) :
    p = q := by
  have hslice (j : Fin n) :
      p.map (evalRingHom (grid j)) = q.map (evalRingHom (grid j)) := by
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ (grid_strictMono hn).injective
      (fun i => h i j) ?_
    simpa only [Fintype.card_fin, max_lt_iff] using
      And.intro (natDegree_map_le.trans_lt hp.1 :
        (p.map (evalRingHom (grid j))).natDegree < n)
        (natDegree_map_le.trans_lt hq.1 :
          (q.map (evalRingHom (grid j))).natDegree < n)
  apply Polynomial.ext
  intro k
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (grid_strictMono hn).injective ?_ ?_
  · intro j
    simpa only [coeff_map, coe_evalRingHom] using
      congrArg (fun P : Polynomial ℝ => P.coeff k) (hslice j)
  · simpa only [Fintype.card_fin, max_lt_iff] using And.intro (hp.2.1 k) (hq.2.1 k)

-- The ranks of the diagonal entries recover the permutation.
private theorem eq_of_diagonal {n : ℕ} {p q : Polynomial (Polynomial ℝ)}
    (hp : Admissible n p) (hq : Admissible n q) {σ τ : Equiv.Perm (Fin n)}
    (h : observed p σ = observed q τ) : σ = τ := by
  have hd (i : Fin n) :
      evaluate p (grid (σ i)) (grid (σ i)) = evaluate q (grid (τ i)) (grid (τ i)) :=
    congrFun (congrFun h i) i
  have hmono : StrictMono (fun i => τ (σ.symm i)) := by
    intro i j hij
    apply hq.2.2.1.lt_iff_lt.mp
    change evaluate q (grid (τ (σ.symm i))) (grid (τ (σ.symm i))) <
      evaluate q (grid (τ (σ.symm j))) (grid (τ (σ.symm j)))
    rw [← hd (σ.symm i), ← hd (σ.symm j)]
    simpa only [Equiv.apply_symm_apply] using hp.2.2.1 hij
  apply Equiv.ext
  intro i
  exact (show τ (σ.symm (σ i)) = σ i from hmono.apply_eq).symm.trans
    (congrArg τ (σ.symm_apply_apply i))

end OMA.P_mo_206959

open OMA.P_mo_206959

theorem OMA.solution : type_of% @OMA.S_mo_206959.main := by
  intro n hn x y h
  rcases x with ⟨⟨p, hp⟩, σ⟩
  rcases y with ⟨⟨q, hq⟩, τ⟩
  change observed p σ = observed q τ at h
  have hστ := eq_of_diagonal hp hq h
  subst τ
  have hpq := eq_of_grid hn hp hq (by
    intro i j
    have hij := congrFun (congrFun h (σ.symm i)) (σ.symm j)
    simpa only [observed, Matrix.of_apply, Equiv.apply_symm_apply] using hij)
  subst q
  rfl
