import OMAStatements.S_mo_176114
import Mathlib

-- Problem: Comparison of the smallest eigenvalues of two tridiagonal matrices
-- Source: https://mathoverflow.net/questions/176114
-- Credit: @harryxo

open scoped BigOperators Matrix
open OMA.S_mo_176114

namespace OMA.P_mo_176114

private def Adj {n : ℕ} (j k : Fin n) : Prop :=
  j.val + 1 = k.val ∨ k.val + 1 = j.val

private instance {n : ℕ} (j k : Fin n) : Decidable (Adj j k) := by
  unfold Adj
  infer_instance

private def neighbors {n : ℕ} (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (Adj j)

private def tri {n : ℕ} (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => if j = k then d j else if Adj j k then -1 else 0

private lemma tri_mulVec {n : ℕ} (d u : Fin n → ℝ) (j : Fin n) :
    (tri d).mulVec u j = d j * u j - ∑ k ∈ neighbors j, u k := by
  classical
  rw [Matrix.mulVec_apply_eq_sum, neighbors, Finset.sum_filter]
  have h : ∀ k : Fin n, tri d j k * u k =
      (if j = k then d j * u k else 0) - (if Adj j k then u k else 0) := by
    intro k
    by_cases he : j = k
    · subst k
      simp [tri, Adj]
    · by_cases ha : Adj j k <;> simp [tri, he, ha]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private lemma neighbors_sum {n : ℕ} (u : ℕ → ℝ) (hu : u n = 0) (j : Fin n) :
    (∑ k ∈ neighbors j, u k.val) =
      (if j.val = 0 then 0 else u (j.val - 1)) + u (j.val + 1) := by
  classical
  by_cases hl : j.val = 0
  · by_cases hr : j.val + 1 < n
    · let r : Fin n := ⟨j.val + 1, hr⟩
      have hs : neighbors j = {r} := by
        ext k
        simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Adj, Fin.ext_iff]
        change j.val + 1 = k.val ∨ k.val + 1 = j.val ↔ k.val = j.val + 1
        omega
      simp [hs, hl, r]
    · have he : j.val + 1 = n := by omega
      have hs : neighbors j = ∅ := by
        ext k
        simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, Adj]
        omega
      rw [hs, he, hu]
      simp [hl]
  · let l : Fin n := ⟨j.val - 1, by omega⟩
    by_cases hr : j.val + 1 < n
    · let r : Fin n := ⟨j.val + 1, hr⟩
      have hne : l ≠ r := by
        change ¬ l = r
        rw [Fin.ext_iff]
        change ¬ j.val - 1 = j.val + 1
        omega
      have hs : neighbors j = {l, r} := by
        ext k
        simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Adj, Fin.ext_iff]
        change j.val + 1 = k.val ∨ k.val + 1 = j.val ↔
          k.val = j.val - 1 ∨ k.val = j.val + 1
        omega
      simp [hs, hne, hl, l, r]
    · have he : j.val + 1 = n := by omega
      have hs : neighbors j = {l} := by
        ext k
        simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Adj, Fin.ext_iff]
        change j.val + 1 = k.val ∨ k.val + 1 = j.val ↔ k.val = j.val - 1
        omega
      simp [hs, hl, he, hu, l]

private lemma tri_row {n : ℕ} (d : Fin n → ℝ) (u : ℕ → ℝ) (hu : u n = 0)
    (j : Fin n) :
    (tri d).mulVec (fun k => u k.val) j =
      d j * u j.val - ((if j.val = 0 then 0 else u (j.val - 1)) + u (j.val + 1)) := by
  rw [tri_mulVec, neighbors_sum u hu]

private def diagB {n : ℕ} (j : Fin n) : ℝ := if j.val = 0 then 3 else 2

private def diagA {n : ℕ} (i j : Fin n) : ℝ :=
  2 - (if j.val = 0 then 1 else 0) + (if j = i then 2 else 0)

private lemma matB_eq {n : ℕ} (hn : 2 ≤ n) : matB n hn = tri diagB := by
  ext j k
  by_cases he : j = k
  · subst k
    by_cases hz : j.val = 0 <;>
      norm_num [matB, tridiagH, matE, tri, diagB, Fin.ext_iff, hz]
  · simp [matB, tridiagH, matE, tri, he, Adj, show ¬ (j = ⟨0, by omega⟩ ∧
        k = ⟨0, by omega⟩) from fun h => he (h.1.trans h.2.symm)]

private lemma matA_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : matA n hn i = tri (diagA i) := by
  ext j k
  by_cases he : j = k
  · subst k
    by_cases hz : j.val = 0 <;> by_cases hi : j = i <;>
      simp [matA, tridiagH, matE, tri, diagA, Fin.ext_iff, hz,
        show (j.val = i.val) ↔ j = i from Fin.ext_iff.symm, hi]
  · simp [matA, tridiagH, matE, tri, he, Adj, show ¬ (j = i ∧ k = i) from
        fun h => he (h.1.trans h.2.symm), show ¬ (j = ⟨0, by omega⟩ ∧
        k = ⟨0, by omega⟩) from fun h => he (h.1.trans h.2.symm)]

private lemma tri_hermitian {n : ℕ} (d : Fin n → ℝ) : (tri d).IsHermitian := by
  ext j k
  by_cases he : j = k
  · subst k
    simp [tri]
  · have ha : Adj k j ↔ Adj j k := by unfold Adj; exact or_comm
    simp [tri, he, Ne.symm he, ha]

private lemma all_of_adj_closed {n : ℕ} (P : Fin n → Prop) (a : Fin n) (ha : P a)
    (step : ∀ j k : Fin n, Adj j k → P j → P k) : ∀ b, P b := by
  have up (a b : Fin n) (hab : a.val ≤ b.val) (ha : P a) : P b := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hab
    induction m generalizing b with
    | zero =>
      have he : b = a := Fin.ext (by omega)
      simpa [he] using ha
    | succ m ih =>
      let c : Fin n := ⟨a.val + m, by omega⟩
      exact step c b (Or.inl (by change a.val + m + 1 = b.val; omega)) (ih c (by dsimp [c]; omega) rfl)
  have down (b a : Fin n) (hba : b.val ≤ a.val) (ha : P a) : P b := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hba
    induction m generalizing a with
    | zero =>
      have he : a = b := Fin.ext (by omega)
      simpa [he] using ha
    | succ m ih =>
      let c : Fin n := ⟨b.val + m, by omega⟩
      have hc : P c := step a c (Or.inr (by change b.val + m + 1 = a.val; omega)) ha
      exact ih c (by dsimp [c]; omega) hc rfl
  intro b
  rcases le_total a.val b.val with h | h
  · exact up a b h ha
  · exact down b a h ha

-- At a maximum of the absolute eigenvector divided by the positive test vector,
-- the row inequality bounds the eigenvalue. Equality propagates to each neighbor.
private lemma eigen_compare {n : ℕ} {d u : Fin n → ℝ} {bound μ : ℝ}
    (hu : ∀ j, 0 < u j) (hsub : ∀ j, bound * u j ≤ (tri d).mulVec u j)
    (heig : μ ∈ eigenvalueSet (tri d)) :
    bound ≤ μ ∧ ((∃ j, bound * u j < (tri d).mulVec u j) → bound < μ) := by
  classical
  obtain ⟨v, hv, hvec⟩ := heig
  have hvnz : ∃ j, v j ≠ 0 := by
    by_contra! hz
    exact hv (funext hz)
  obtain ⟨b, hb⟩ := hvnz
  obtain ⟨a, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j => |v j| / u j) ⟨b, Finset.mem_univ _⟩
  let r := |v a| / u a
  have hbound (j : Fin n) : |v j| ≤ r * u j :=
    (div_le_iff₀ (hu j)).mp (hmax j (Finset.mem_univ j))
  have hr : 0 < r :=
    (div_pos (abs_pos.mpr hb) (hu b)).trans_le (hmax b (Finset.mem_univ b))
  have ha : |v a| = r * u a := (eq_div_iff (hu a).ne').mp rfl |>.symm
  have hconstraint (j : Fin n) : (d j - μ) * |v j| ≤ ∑ k ∈ neighbors j, |v k| := by
    have hrow := congrFun hvec j
    rw [tri_mulVec] at hrow
    change d j * v j - (∑ k ∈ neighbors j, v k) = μ * v j at hrow
    have he : (d j - μ) * v j = ∑ k ∈ neighbors j, v k := by linarith
    calc
      (d j - μ) * |v j| ≤ |d j - μ| * |v j| :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      _ = |∑ k ∈ neighbors j, v k| := by rw [← abs_mul, he]
      _ ≤ ∑ k ∈ neighbors j, |v k| := Finset.abs_sum_le_sum_abs _ _
  have hupper (j : Fin n) : ∑ k ∈ neighbors j, r * u k ≤ (d j - bound) * (r * u j) := by
    have hj := hsub j
    rw [tri_mulVec] at hj
    rw [← Finset.mul_sum]
    calc
      r * ∑ k ∈ neighbors j, u k ≤ r * ((d j - bound) * u j) := by
        apply mul_le_mul_of_nonneg_left _ hr.le
        linarith
      _ = (d j - bound) * (r * u j) := by ring
  have chain (j : Fin n) (hj : |v j| = r * u j) :
      (d j - μ) * (r * u j) ≤ (d j - bound) * (r * u j) := by
    calc
      (d j - μ) * (r * u j) ≤ ∑ k ∈ neighbors j, |v k| := by simpa only [hj] using hconstraint j
      _ ≤ ∑ k ∈ neighbors j, r * u k := Finset.sum_le_sum fun k _ => hbound k
      _ ≤ (d j - bound) * (r * u j) := hupper j
  have hle : bound ≤ μ := by
    have h := (mul_le_mul_iff_of_pos_right (mul_pos hr (hu a))).mp (chain a ha)
    linarith
  refine ⟨hle, ?_⟩
  rintro ⟨j, hj⟩
  by_contra! h
  have heq : μ = bound := le_antisymm h hle
  have hstep (p q : Fin n) (hpq : Adj p q) (hp : |v p| = r * u p) :
      |v q| = r * u q := by
    by_contra hne
    have hq : q ∈ neighbors p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩
    have hlt : ∑ k ∈ neighbors p, |v k| < ∑ k ∈ neighbors p, r * u k :=
      Finset.sum_lt_sum (fun k _ => hbound k) ⟨q, hq, lt_of_le_of_ne (hbound q) hne⟩
    have hc := hconstraint p
    rw [heq, hp] at hc
    exact (not_lt_of_ge ((hupper p).trans hc)) hlt
  have hmaxj := all_of_adj_closed (fun k => |v k| = r * u k) a ha hstep j
  have hc := hconstraint j
  rw [heq, hmaxj] at hc
  have hs : (d j - bound) * (r * u j) ≤ r * ∑ k ∈ neighbors j, u k := by
    rw [Finset.mul_sum]
    exact hc.trans (Finset.sum_le_sum fun k _ => hbound k)
  have hs' : (d j - bound) * u j ≤ ∑ k ∈ neighbors j, u k := by
    apply (mul_le_mul_iff_of_pos_left hr).mp
    calc
      r * ((d j - bound) * u j) = (d j - bound) * (r * u j) := by ring
      _ ≤ _ := hs
  rw [tri_mulVec] at hj
  linarith

private lemma eigenvalueSet_eq_spectrum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    eigenvalueSet M = spectrum ℝ M := by
  ext μ
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · rintro ⟨v, hv, hvec⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr
        (by simpa only [Matrix.toLin'_apply] using hvec), hv⟩)
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    obtain ⟨hm, hn⟩ := Module.End.hasEigenvector_iff.mp hv
    exact ⟨v, hn, by simpa only [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.mp hm⟩

private lemma tri_has_least {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) :
    ∃ μ, IsLeast (eigenvalueSet (tri d)) μ := by
  let hM := tri_hermitian d
  rw [eigenvalueSet_eq_spectrum, hM.spectrum_real_eq_range_eigenvalues]
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ hM.eigenvalues
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨hM.eigenvalues i, ⟨i, rfl⟩, by rintro _ ⟨k, rfl⟩; exact hi k (Finset.mem_univ _)⟩


private noncomputable def angle (n : ℕ) : ℝ :=
  2 * Real.pi / (2 * (n : ℝ) + 1)

private noncomputable def phase (n j : ℕ) : ℝ :=
  ((j : ℝ) + 1 / 2) * angle n

private noncomputable def target (n : ℕ) : ℝ := 2 - 2 * Real.cos (angle n)

private lemma angle_pos (n : ℕ) : 0 < angle n := by
  unfold angle
  positivity

private lemma phase_pos (n j : ℕ) : 0 < phase n j :=
  mul_pos (by positivity) (angle_pos n)

private lemma phase_strictMono (n : ℕ) : StrictMono (phase n) := by
  intro j k hjk
  unfold phase
  have hc : (j : ℝ) < (k : ℝ) := by exact_mod_cast (show j < k from hjk)
  exact mul_lt_mul_of_pos_right (add_lt_add_of_lt_of_le hc le_rfl) (angle_pos n)

private lemma phase_end (n : ℕ) : phase n n = Real.pi := by
  unfold phase angle
  have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma phase_succ (n j : ℕ) : phase n (j + 1) = phase n j + angle n := by
  simp only [phase, Nat.cast_add, Nat.cast_one]
  ring

private lemma phase_pred (n j : ℕ) (h : j ≠ 0) :
    phase n (j - 1) = phase n j - angle n := by
  have hj : j - 1 + 1 = j := by omega
  have hs := phase_succ n (j - 1)
  rw [hj] at hs
  linarith

private lemma sin_recur (x θ : ℝ) :
    Real.sin (x - θ) + Real.sin (x + θ) = 2 * Real.cos θ * Real.sin x := by
  rw [Real.sin_sub, Real.sin_add]
  ring

private lemma cos_recur (x θ : ℝ) :
    Real.cos (x - θ) + Real.cos (x + θ) = 2 * Real.cos θ * Real.cos x := by
  rw [Real.cos_sub, Real.cos_add]
  ring

private lemma sin_first (n : ℕ) :
    Real.sin (phase n 1) = (2 * Real.cos (angle n) + 1) * Real.sin (phase n 0) := by
  have hneg : phase n 0 - angle n = -(phase n 0) := by simp [phase]; ring
  have h := sin_recur (phase n 0) (angle n)
  rw [hneg, Real.sin_neg, ← phase_succ n 0] at h
  linarith

private lemma cos_first (n : ℕ) :
    Real.cos (phase n 1) = (2 * Real.cos (angle n) - 1) * Real.cos (phase n 0) := by
  have hneg : phase n 0 - angle n = -(phase n 0) := by simp [phase]; ring
  have h := cos_recur (phase n 0) (angle n)
  rw [hneg, Real.cos_neg, ← phase_succ n 0] at h
  linarith

private lemma sin_step (n j : ℕ) (hj : j ≠ 0) :
    Real.sin (phase n (j - 1)) + Real.sin (phase n (j + 1)) =
      2 * Real.cos (angle n) * Real.sin (phase n j) := by
  rw [phase_pred n j hj, phase_succ]
  exact sin_recur _ _

private lemma cos_step (n j : ℕ) (hj : j ≠ 0) :
    Real.cos (phase n (j - 1)) + Real.cos (phase n (j + 1)) =
      2 * Real.cos (angle n) * Real.cos (phase n j) := by
  rw [phase_pred n j hj, phase_succ]
  exact cos_recur _ _

private lemma sin_phase_pos {n j : ℕ} (hj : j < n) : 0 < Real.sin (phase n j) := by
  apply Real.sin_pos_of_pos_of_lt_pi (phase_pos n j)
  rw [← phase_end n]
  exact phase_strictMono n hj

private lemma least_B (n : ℕ) (hn : 2 ≤ n) :
    IsLeast (eigenvalueSet (matB n hn)) (target n) := by
  rw [matB_eq hn]
  let u : Fin n → ℝ := fun j => Real.sin (phase n j.val)
  have hu (j : Fin n) : 0 < u j := sin_phase_pos j.isLt
  have huv : (tri diagB).mulVec u = target n • u := by
    funext j
    change (tri diagB).mulVec (fun k => Real.sin (phase n k.val)) j =
      target n * Real.sin (phase n j.val)
    rw [tri_row diagB (fun k => Real.sin (phase n k)) (by simp [phase_end])]
    by_cases hj : j.val = 0
    · simp only [diagB, hj, if_true, zero_add]
      have hs := sin_first n
      unfold target
      linarith
    · simp only [diagB, hj, if_false]
      have hs := sin_step n j.val hj
      unfold target
      linarith
  have hmem : target n ∈ eigenvalueSet (tri (n := n) diagB) := by
    refine ⟨u, ?_, huv⟩
    intro hzero
    have hp := hu ⟨0, by omega⟩
    simp [hzero] at hp
  refine ⟨hmem, ?_⟩
  intro μ hμ
  have hsub (j : Fin n) : target n * u j ≤ (tri diagB).mulVec u j := by rw [huv]; rfl
  exact (eigen_compare hu hsub hμ).1

private lemma phase_le_half_pi {n k : ℕ} (hk : 2 * k < n) :
    phase n k ≤ Real.pi / 2 := by
  have hcNat : 2 * k + 1 ≤ n := by omega
  have hc : 2 * (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hcNat
  unfold phase angle
  have hden : 0 < (2 * (n : ℝ) + 1) := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hden]
  have hm := mul_le_mul_of_nonneg_right hc Real.pi_pos.le
  nlinarith [Real.pi_pos]

private lemma lower_A (n : ℕ) (hn : 2 ≤ n) (i : Fin n)
    (hi : 1 ≤ i.val) (hmid : 2 * (i.val + 1) < n) :
    ∃ μ : ℝ, IsLeast (eigenvalueSet (matA n hn i)) μ ∧ target n < μ := by
  rw [matA_eq hn]
  let s : ℕ → ℝ := fun k => Real.sin (phase n k)
  let c : ℕ → ℝ := fun k => Real.cos (phase n k)
  have hcp (k : ℕ) (hk : k ≤ i.val) : 0 < c k := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨by linarith [phase_pos n k, Real.pi_pos], ?_⟩
    exact ((phase_strictMono n) (show k < i.val + 1 by omega)).trans_le
      (phase_le_half_pi hmid)
  let t := s i.val / c i.val
  have ht : 0 < t := div_pos (sin_phase_pos i.isLt) (hcp i.val le_rfl)
  have hjoin : t * c i.val = s i.val := div_mul_cancel₀ _ (hcp i.val le_rfl).ne'
  -- Match a cosine at the reflecting left boundary to a sine at the right boundary.
  let w : ℕ → ℝ := fun k => if k < i.val then t * c k else s k
  have w_right (k : ℕ) (hk : i.val ≤ k) : w k = s k := if_neg (not_lt.mpr hk)
  have w_left (k : ℕ) (hk : k ≤ i.val) : w k = t * c k := by
    rcases lt_or_eq_of_le hk with h | rfl
    · exact if_pos h
    · rw [w_right _ le_rfl, hjoin]
  have hw_end : w n = 0 := by
    rw [w_right _ i.isLt.le]
    simp [s, phase_end]
  let u : Fin n → ℝ := fun j => w j.val
  have hu (j : Fin n) : 0 < u j := by
    change 0 < w j.val
    rcases le_total j.val i.val with h | h
    · rw [w_left _ h]
      exact mul_pos ht (hcp _ h)
    · rw [w_right _ h]
      exact sin_phase_pos j.isLt
  -- The raised diagonal makes the residual strictly positive at the join.
  have hstrict : target n * u i < (tri (diagA i)).mulVec u i := by
    change target n * w i.val < (tri (diagA i)).mulVec (fun k => w k.val) i
    rw [tri_row _ w hw_end]
    have hnz : i.val ≠ 0 := by omega
    simp only [diagA, hnz, if_false, if_true]
    rw [w_right _ le_rfl, w_right (i.val + 1) (by omega : i.val ≤ i.val + 1),
      w_left (i.val - 1) (by omega : i.val - 1 ≤ i.val)]
    have hnext : 0 ≤ c (i.val + 1) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [phase_pos n (i.val + 1), Real.pi_pos],
        phase_le_half_pi hmid⟩
    have hh : c (i.val - 1) + c (i.val + 1) =
        2 * Real.cos (angle n) * c i.val := cos_step n i.val hnz
    have hprev : c (i.val - 1) ≤ 2 * c i.val := by
      have hm := mul_le_mul_of_nonneg_right (Real.cos_le_one (angle n)) (hcp _ le_rfl).le
      linarith
    have hb := mul_le_mul_of_nonneg_left hprev ht.le
    have hs : s (i.val - 1) + s (i.val + 1) =
        2 * Real.cos (angle n) * s i.val := sin_step n i.val hnz
    have hsp : 0 < s (i.val - 1) := sin_phase_pos (by omega : i.val - 1 < n)
    unfold target
    nlinarith only [hb, hjoin, hs, hsp]
  have hres (j : Fin n) : target n * u j ≤ (tri (diagA i)).mulVec u j := by
    by_cases he : j = i
    · subst j
      exact hstrict.le
    change target n * w j.val ≤ (tri (diagA i)).mulVec (fun k => w k.val) j
    rw [tri_row _ w hw_end]
    rcases lt_trichotomy j.val i.val with hlt | heVal | hgt
    · have hj_ne : j ≠ i := fun h => (ne_of_lt hlt) (congrArg Fin.val h)
      rw [w_left _ hlt.le, w_left (j.val + 1) (by omega : j.val + 1 ≤ i.val)]
      by_cases hz : j.val = 0
      · simp only [diagA, hz, hj_ne, if_true, if_false, zero_add]
        have hh : c 1 = (2 * Real.cos (angle n) - 1) * c 0 := cos_first n
        rw [hh]
        unfold target
        apply le_of_eq
        ring
      · simp only [diagA, hz, hj_ne, if_false]
        rw [w_left (j.val - 1) (by omega : j.val - 1 ≤ i.val)]
        have hh : c (j.val - 1) + c (j.val + 1) =
            2 * Real.cos (angle n) * c j.val := cos_step n j.val hz
        unfold target
        linear_combination t * hh
    · exact (he (Fin.ext heVal)).elim
    · have hnz : j.val ≠ 0 := by omega
      have hj_ne : j ≠ i := fun h => (ne_of_gt hgt) (congrArg Fin.val h)
      simp only [diagA, hnz, hj_ne, if_false]
      rw [w_right _ hgt.le, w_right (j.val - 1) (by omega : i.val ≤ j.val - 1),
        w_right (j.val + 1) (by omega : i.val ≤ j.val + 1)]
      have hs : s (j.val - 1) + s (j.val + 1) =
          2 * Real.cos (angle n) * s j.val := sin_step n j.val hnz
      unfold target
      linarith
  obtain ⟨μ, hμ⟩ := tri_has_least (by omega : 0 < n) (diagA i)
  exact ⟨μ, hμ, (eigen_compare hu hres hμ.1).2 ⟨i, hstrict⟩⟩

theorem comparison (n : ℕ) (hn : 2 ≤ n) :
    IsLeast (eigenvalueSet (matB n hn))
      (2 - 2 * Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))) ∧
    ∀ i : Fin n, 1 ≤ i.val → 2 * (i.val + 1) < n →
      ∃ μA : ℝ, IsLeast (eigenvalueSet (matA n hn i)) μA ∧
        2 - 2 * Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1)) < μA := by
  exact ⟨least_B n hn, fun i hi hmid => lower_A n hn i hi hmid⟩

end OMA.P_mo_176114

theorem OMA.solution : type_of% @OMA.S_mo_176114.main := by
  exact OMA.P_mo_176114.comparison
