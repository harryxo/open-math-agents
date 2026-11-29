import OMAStatements.S_mo_253493
import Mathlib

open Matrix NormedSpace Set
open scoped Matrix.Norms.Operator

namespace OMA.P_mo_253493

open OMA.S_mo_253493

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def entry (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma pow_entry_nonneg (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (k : ℕ) (i j : ι) : 0 ≤ (A ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)

private lemma exp_entry_nonneg (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (i j : ι) : 0 ≤ exp A i j := by
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL (entry i j)
  change HasSum (fun k : ℕ => ((↑(Nat.factorial k) : ℝ)⁻¹ : ℝ) * (A ^ k) i j)
    (exp A i j) at h
  rw [← h.tsum_eq]
  exact tsum_nonneg fun k => mul_nonneg (by positivity) (pow_entry_nonneg A hA k i j)

-- Adding a scalar multiple of the identity permits entrywise positivity
-- to be read from the exponential series.
private lemma exp_nonneg_of_offDiag (A : Matrix ι ι ℝ) (c : ℝ)
    (hc : ∀ i j, 0 ≤ (A + c • (1 : Matrix ι ι ℝ)) i j)
    {t : ℝ} (ht : 0 ≤ t) (i j : ι) : 0 ≤ exp (t • A) i j := by
  let D : Matrix ι ι ℝ := (-(t * c)) • 1
  have hD : exp D = Real.exp (-(t * c)) • (1 : Matrix ι ι ℝ) := by
    have hD' : D = Matrix.diagonal (fun _ : ι => -(t * c)) := by
      ext i j
      by_cases hij : i = j <;> simp [D, hij]
    rw [hD', Matrix.exp_diagonal]
    ext i j
    by_cases hij : i = j <;>
      simp [hij, Real.exp_eq_exp_ℝ]
  have hcomm : Commute (t • (A + c • (1 : Matrix ι ι ℝ))) D := by
    dsimp [D]
    exact (Commute.one_right _).smul_right _
  have heq : t • (A + c • (1 : Matrix ι ι ℝ)) + D = t • A := by
    simp [D, smul_add, smul_smul]
  rw [← heq, Matrix.exp_add_of_commute _ _ hcomm, hD, mul_smul_comm, mul_one]
  exact mul_nonneg (Real.exp_pos _).le
    (exp_entry_nonneg _ (fun i j => mul_nonneg ht (hc i j)) i j)

private lemma expCompDerivative (A : Matrix ι ι ℝ) (T s : ℝ) (i j : ι) :
    HasDerivAt (fun u : ℝ => exp ((T - u) • A) i j)
      (-(exp ((T - s) • A) * A) i j) s := by
  have hx (u : ℝ) : HasDerivAt (fun v : ℝ => exp (v • A) i j)
      ((exp (u • A) * A) i j) u :=
    (entry i j).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const A u)
  have hs : HasDerivAt (fun u : ℝ => T - u) (-1) s :=
    (hasDerivAt_id s).const_sub T
  simpa only [Function.comp_def, mul_neg_one] using (hx (T - s)).comp s hs

-- Differentiate exp((T-s) A) g(s). The two terms combine into the
-- product of the nonnegative propagator and the residual g' - A g.
private lemma compareExp (A : Matrix ι ι ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hpos : ∀ t : ℝ, 0 ≤ t → ∀ i j, 0 ≤ exp (t • A) i j)
    (g g' : ℝ → ι → ℝ)
    (hg : ∀ s i, HasDerivAt (fun u => g u i) (g' s i) s)
    (i : ι) :
    (∀ s ∈ Icc (0 : ℝ) T, ∀ j, (A *ᵥ g s) j ≤ g' s j) →
    (exp (T • A) *ᵥ g 0) i ≤ g T i := by
  intro hres
  let F (s : ℝ) := (exp ((T - s) • A) *ᵥ g s) i
  have hF (s : ℝ) :
      HasDerivAt F ((exp ((T - s) • A) *ᵥ (g' s - A *ᵥ g s)) i) s := by
    let E := exp ((T - s) • A)
    have H := HasDerivAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      (expCompDerivative A T s i j).mul (hg s j))
    have hproduct : (E *ᵥ (g' s - A *ᵥ g s)) i =
        ∑ j, ((-(E * A)) i j * g s j + E i j * g' s j) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.neg_apply, neg_mul,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
    change HasDerivAt F ((E *ᵥ (g' s - A *ᵥ g s)) i) s
    rw [hproduct]
    exact H
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) T)
    (fun s _ => (hF s).continuousAt.continuousWithinAt)
    (fun s _ => (hF s).differentiableAt.differentiableWithinAt) (fun s hs => by
      have hs' : s ∈ Icc (0 : ℝ) T := interior_subset hs
      rw [(hF s).deriv]
      apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (hpos _ (sub_nonneg.mpr hs'.2) i j)
        (sub_nonneg.mpr (hres s hs' j)))
  simpa [F] using hmono (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)
    (show T ∈ Icc (0 : ℝ) T from ⟨hT, le_rfl⟩) hT

private lemma compareExpUpper (A : Matrix ι ι ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hpos : ∀ t : ℝ, 0 ≤ t → ∀ i j, 0 ≤ exp (t • A) i j)
    (g g' : ℝ → ι → ℝ)
    (hg : ∀ s i, HasDerivAt (fun u => g u i) (g' s i) s)
    (i : ι)
    (hres : ∀ s ∈ Icc (0 : ℝ) T, ∀ j, g' s j ≤ (A *ᵥ g s) j) :
    g T i ≤ (exp (T • A) *ᵥ g 0) i := by
  have h := compareExp A hT hpos (fun s => -g s) (fun s => -g' s)
    (fun s j => (hg s j).neg) i
    (fun s hs j => by simpa [Matrix.mulVec_neg] using neg_le_neg (hres s hs j))
  simpa [Matrix.mulVec_neg] using h

private lemma tridiagonal_exp_nonneg (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (t : ℝ) (ht : 0 ≤ t) (i j : Fin (2 * N + 1)) :
    0 ≤ exp (t • tridiagonal N a b) i j := by
  apply exp_nonneg_of_offDiag (tridiagonal N a b) (a * N) _ ht
  intro u v
  by_cases huv : u = v
  · subst v
    have hn : ¬ Adjacent u u := by simp [Adjacent]
    simp [tridiagonal, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, diagonalRate, hn]
    nlinarith [mul_nonneg ha (show (0 : ℝ) ≤ u.val by positivity)]
  · simp only [tridiagonal, Matrix.add_apply, Matrix.diagonal_apply_ne _ huv,
      Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, smul_zero, add_zero, zero_add]
    split_ifs <;> positivity

private lemma solution_bounds (N : ℕ) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin (2 * N + 1)) :
    Real.exp (diagonalRate N a i * t) ≤ solutionVector N a b t i ∧
    solutionVector N a b t i ≤ Real.exp ((diagonalRate N a i + 2 * b * Real.exp a) * t) := by
  let A := tridiagonal N a b
  let d := diagonalRate N a
  let hpos := tridiagonal_exp_nonneg N ha hb
  let g (c s : ℝ) (j : Fin (2 * N + 1)) := Real.exp ((d j + c) * s)
  have hg (c s : ℝ) (j : Fin (2 * N + 1)) :
      HasDerivAt (fun u => g c u j) ((d j + c) * g c s j) s := by
    simpa [g, mul_comm] using (((hasDerivAt_id s).const_mul (d j + c)).exp)
  have hsplit (c s : ℝ) (j : Fin (2 * N + 1)) :
      (A *ᵥ g c s) j = d j * g c s j +
        ∑ k ∈ (Finset.univ.filter (Adjacent j)), b * g c s k := by
    change ((Matrix.diagonal d + Matrix.of (fun u v => if Adjacent u v then b else 0))
      *ᵥ g c s) j = _
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
    congr 1
    simp [Matrix.mulVec, dotProduct, Finset.sum_filter, ite_mul]
  constructor
  · have h :=
      compareExpUpper A ht.1 hpos (g 0) (fun s j => (d j + 0) * g 0 s j)
        (hg 0) i (fun s _ j => by
          rw [hsplit, add_zero]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ =>
            mul_nonneg hb (Real.exp_pos _).le))
    simpa [g, solutionVector, A, d] using h
  · let K := 2 * b * Real.exp a
    have h :=
      compareExp A ht.1 hpos (g K) (fun s j => (d j + K) * g K s j) (hg K) i
        (fun s hs j => by
          rw [hsplit, add_mul]
          apply add_le_add_right
          let S := Finset.univ.filter (Adjacent j)
          have hcard : S.card ≤ 2 := by
            let valEmbedding : Fin (2 * N + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
            have hsub : S.map valEmbedding ⊆ {j.val + 1, j.val - 1} := by
              intro v hv
              obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hv
              have hAdj := (Finset.mem_filter.mp hk).2
              simp only [Adjacent] at hAdj
              simp only [valEmbedding, Function.Embedding.coeFn_mk, Finset.mem_insert,
                Finset.mem_singleton]
              omega
            have hle := Finset.card_le_card hsub
            rw [Finset.card_map] at hle
            exact hle.trans Finset.card_le_two
          have hterm (k : Fin (2 * N + 1)) (hk : k ∈ S) :
              b * g K s k ≤ (b * Real.exp a) * g K s j := by
            have hAdj := (Finset.mem_filter.mp hk).2
            have hidx : (k.val : ℝ) ≤ (j.val : ℝ) + 1 := by
              exact_mod_cast (show k.val ≤ j.val + 1 by rcases hAdj with h | h <;> omega)
            have hd : d k ≤ d j + a := by
              dsimp [d, diagonalRate]
              nlinarith [mul_nonneg ha (sub_nonneg.mpr hidx)]
            have hs1 : s ≤ 1 := hs.2.trans ht.2
            have hExp : g K s k ≤ Real.exp a * g K s j := by
              simp only [g, ← Real.exp_add]
              apply Real.exp_le_exp.mpr
              nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hd),
                mul_nonneg ha (sub_nonneg.mpr hs1)]
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hExp hb
          calc
            (∑ k ∈ S, b * g K s k) ≤ ∑ _k ∈ S, (b * Real.exp a) * g K s j :=
              Finset.sum_le_sum hterm
            _ ≤ K * g K s j := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hc : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
              dsimp [K]
              have hz : 0 ≤ (b * Real.exp a) * g K s j := by
                exact mul_nonneg (mul_nonneg hb (Real.exp_pos _).le) (Real.exp_pos _).le
              nlinarith [mul_nonneg hz (sub_nonneg.mpr hc)])
    simpa [g, solutionVector, A, d, K] using h

end OMA.P_mo_253493

open OMA.S_mo_253493 OMA.P_mo_253493

theorem OMA.solution : type_of% @OMA.S_mo_253493.main := by
  intro a b t ha hb ht
  let K := 2 * b * Real.exp a
  refine ⟨Real.exp ((a + K) * t), Real.exp ((a + K) * t),
    Real.exp_pos _, Real.exp_pos _, ?_⟩
  intro N i j hij
  have hi := solution_bounds N ha hb.le ht i
  have hj := solution_bounds N ha hb.le ht j
  have hdiff : diagonalRate N a j = diagonalRate N a i + a := by
    have hjval : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hij.symm
    simp [diagonalRate, hjval]
    ring
  constructor
  · apply (div_le_iff₀ ((Real.exp_pos _).trans_le hi.1)).2
    apply hj.2.trans
    rw [hdiff]
    calc
      Real.exp ((diagonalRate N a i + a + K) * t) =
          Real.exp ((a + K) * t) * Real.exp (diagonalRate N a i * t) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [K]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi.1 (Real.exp_pos _).le
  · apply (div_le_iff₀ ((Real.exp_pos _).trans_le hj.1)).2
    apply hi.2.trans
    calc
      Real.exp ((diagonalRate N a i + 2 * b * Real.exp a) * t) ≤
          Real.exp ((a + K) * t) * Real.exp (diagonalRate N a j * t) := by
        rw [← Real.exp_add, hdiff, Real.exp_le_exp]
        dsimp [K]
        nlinarith [mul_nonneg ha ht.1]
      _ ≤ _ := mul_le_mul_of_nonneg_left hj.1 (Real.exp_pos _).le
