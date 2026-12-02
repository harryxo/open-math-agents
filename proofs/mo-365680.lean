import OMAStatements.S_mo_365680
import Mathlib

namespace OMA.P_mo_365680

open Finset Polynomial
open scoped BigOperators

open OMA.S_mo_365680 (LowerPair fromElementary shiftedResultant expression)

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem fromElementary_map (φ : R →+* S) {n : ℕ} (e : Fin (n + 1) → R) :
    (fromElementary e).map φ = fromElementary (fun j => φ (e j)) := by
  simp [fromElementary, Polynomial.map_sum]

private theorem fromElementary_prod {n : ℕ} (x : Fin n → R) :
    fromElementary (n := n) (fun j => (univ.val.map x).esymm j) =
      ∏ i, (X - C (x i)) := by
  rw [fromElementary, Fin.sum_univ_eq_sum_range
    (fun j : ℕ => (-1) ^ j * (C ((univ.val.map x).esymm j) * X ^ (n - j))) (n + 1)]
  simpa only [Finset.prod, Multiset.map_map, Function.comp_def, Multiset.card_map,
    Finset.card_val, Finset.card_univ, Fintype.card_fin] using
    (Multiset.prod_X_sub_X_eq_sum_esymm (univ.val.map x)).symm

private theorem shiftedResultant_map (φ : R →+* S) (n : ℕ) (f : R[X]) :
    (shiftedResultant n f).map φ = shiftedResultant n (f.map φ) := by
  dsimp only [shiftedResultant]
  change Polynomial.mapRingHom φ _ = _
  rw [← Polynomial.resultant_map_map _ _ _ _ (Polynomial.mapRingHom φ)]
  have hmap : (f.map (C : R →+* R[X])).map (Polynomial.mapRingHom φ) =
      (f.map φ).map C := by
    rw [Polynomial.map_map, Polynomial.map_map, Polynomial.mapRingHom_comp_C]
  have hshift : (X + C (X : R[X])).map (Polynomial.mapRingHom φ) =
      X + C (X : S[X]) := by
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    change (X : S[X][X]) + C ((X : R[X]).map φ) = _
    rw [Polynomial.map_X]
  rw [Polynomial.map_comp, hmap, hshift]

private theorem shiftedResultant_prod [Nontrivial R] {n : ℕ} (x : Fin n → R) :
    shiftedResultant n (∏ i, (X - C (x i))) =
      ∏ i, ∏ j, (X + C (x i - x j)) := by
  let l (i : Fin n) : Polynomial (Polynomial R) := X - C (C (x i))
  let r (j : Fin n) : Polynomial (Polynomial R) := X + C (X - C (x j))
  have hleft : (∏ i, (X - C (x i))).map (C : R →+* R[X]) = ∏ i, l i := by
    change Polynomial.mapRingHom (C : R →+* R[X]) _ = _
    simp [l]
  have hright : (∏ i, l i).comp (X + C X) = ∏ j, r j := by
    rw [Polynomial.prod_comp]
    apply Finset.prod_congr rfl
    intro j _
    simp [l, r, map_sub]
    ring
  have hmonic (i : Fin n) : (l i).Monic := monic_X_sub_C _
  have hdegree : (∏ i, l i).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic univ l (fun i _ => hmonic i)]
    simp [l, natDegree_sub_C]
  have hbound : (∏ i, r i).natDegree ≤ n := by
    have hr (i : Fin n) : (r i).natDegree = 1 := natDegree_X_add_C _
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simp [hr]
  dsimp only [shiftedResultant]
  rw [hleft, hright]
  calc
    (∏ i, l i).resultant (∏ i, r i) n n =
        (∏ i, l i).resultant (∏ i, r i) (∏ i, l i).natDegree n :=
      congrArg (fun d => (∏ i, l i).resultant (∏ i, r i) d n) hdegree.symm
    _ = ∏ i, (l i).resultant (∏ j, r j) (l i).natDegree n :=
      Polynomial.resultant_prod_left _ _ _ _ (by simp [Monic.def.mp (hmonic _)]) hbound
    _ = ∏ i, ∏ j, (X + C (x i - x j)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [show (l i).natDegree = 1 by simp [l, natDegree_sub_C]]
      change (X - C (C (x i))).resultant (∏ j, r j) 1 n = _
      rw [Polynomial.resultant_X_sub_C_left _ _ _ hbound, Polynomial.eval_prod]
      apply Finset.prod_congr rfl
      intro j _
      simp [r, map_sub]
      ring

private theorem prod_sq_differences {n : ℕ} (x : Fin n → R) :
    (∏ i, ∏ j, (X + C (x i - x j))) =
      X ^ n * ∏ p : LowerPair n, (X ^ 2 - C ((x p.val.1 - x p.val.2) ^ 2)) := by
  let f (i j : Fin n) : R[X] := X + C (x i - x j)
  have hrow (i : Fin n) : (∏ j, f j i) = X * ∏ j ∈ {i}ᶜ, f j i := by
    rw [← Finset.prod_mul_prod_compl {i} (fun j => f j i), Finset.prod_singleton]
    simp [f]
  have hpair :
      (∏ i, ∏ j ∈ Finset.Ioi i, f j i * f i j) =
        ∏ p : LowerPair n, (X ^ 2 - C ((x p.val.1 - x p.val.2) ^ 2)) := by
    let q (p : Fin n × Fin n) : R[X] := f p.1 p.2 * f p.2 p.1
    calc
      (∏ i, ∏ j ∈ Finset.Ioi i, f j i * f i j) =
          ∏ p : LowerPair n, q p.val := by
        rw [← Finset.prod_subtype
          (univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) (by simp) q,
          Finset.prod_filter, Fintype.prod_prod_type_right]
        simp_rw [← Finset.prod_filter]
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr
        · ext j
          simp
        · intro j _
          rfl
      _ = _ := by
        apply Finset.prod_congr rfl
        intro p _
        dsimp [q, f]
        rw [map_pow, map_sub, map_sub]
        ring
  change (∏ i, ∏ j, f i j) = _
  calc
    (∏ i, ∏ j, f i j) = ∏ i, ∏ j, f j i := Finset.prod_comm
    _ = ∏ i, X * ∏ j ∈ {i}ᶜ, f j i := Finset.prod_congr rfl (fun i _ => hrow i)
    _ = X ^ n * ∏ i, ∏ j ∈ Finset.Ioi i, f j i * f i j := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag]
      simp
    _ = _ := by rw [hpair]

private theorem coeff_sq_differences {n k : ℕ} (x : Fin n → R)
    (hk : k ≤ Fintype.card (LowerPair n)) :
    (X ^ n * ∏ p : LowerPair n, (X ^ 2 - C ((x p.val.1 - x p.val.2) ^ 2))).coeff
        (n + 2 * (Fintype.card (LowerPair n) - k)) =
      (-1) ^ k * (univ.val.map (fun p : LowerPair n => (x p.val.1 - x p.val.2) ^ 2)).esymm k := by
  let d (p : LowerPair n) := (x p.val.1 - x p.val.2) ^ 2
  let m := Fintype.card (LowerPair n)
  let h := ∏ p : LowerPair n, (X - C (d p))
  have hexpand : (∏ p : LowerPair n, (X ^ 2 - C (d p))) = expand R 2 h := by
    simp [h, map_prod]
  change (X ^ n * ∏ p : LowerPair n, (X ^ 2 - C (d p))).coeff (n + 2 * (m - k)) =
    (-1) ^ k * (univ.val.map d).esymm k
  rw [hexpand, Nat.add_comm n, coeff_X_pow_mul, coeff_expand_mul' (by decide : 0 < 2)]
  have hle : m - k ≤ (univ.val.map d).card := by simp [m]
  have hv := Multiset.prod_X_sub_C_coeff (univ.val.map d) hle
  simpa only [h, m, Finset.prod, Multiset.map_map, Function.comp_def, Multiset.card_map,
    Finset.card_val, Finset.card_univ, Nat.sub_sub_self hk] using hv

theorem formula (n k : ℕ) (hk : k ≤ Fintype.card (LowerPair n)) :
    MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1))
      (expression n k) =
    MvPolynomial.aeval
      (fun p : LowerPair n => (MvPolynomial.X p.val.1 - MvPolynomial.X p.val.2) ^ 2)
      (MvPolynomial.esymm (LowerPair n) ℤ k) := by
  let φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℤ :=
    (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1))).toRingHom
  let x : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
  let f : Polynomial (MvPolynomial (Fin n) ℤ) :=
    fromElementary (n := n) (fun j => Fin.cases 1 x j)
  have he (j : Fin (n + 1)) : φ (Fin.cases 1 x j) = (univ.val.map x).esymm j := by
    rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) ℤ (j : ℕ) x]
    simp only [x, MvPolynomial.aeval_X_left_apply]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [MvPolynomial.esymm_zero]
    · simp [φ]
  have hmap : f.map φ = ∏ i, (X - C (x i)) := by
    dsimp only [f]
    rw [fromElementary_map]
    simp_rw [he]
    exact fromElementary_prod x
  change φ ((-1) ^ k * (shiftedResultant n f).coeff
    (n + 2 * (Fintype.card (LowerPair n) - k))) = _
  rw [map_mul, map_pow, map_neg, map_one, ← Polynomial.coeff_map,
    shiftedResultant_map, hmap, shiftedResultant_prod, prod_sq_differences,
    coeff_sq_differences x hk, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hsign : (-1 : MvPolynomial (Fin n) ℤ) ^ (k + k) = 1 :=
    Even.neg_one_pow ⟨k, rfl⟩
  rw [← mul_assoc, ← pow_add, hsign, one_mul]

end OMA.P_mo_365680

theorem OMA.solution : type_of% @OMA.S_mo_365680.main := by
  intro n _ k hk
  exact OMA.P_mo_365680.formula n k hk
