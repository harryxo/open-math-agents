import OMAStatements.S_mo_220367
import Mathlib

namespace OMA.P_mo_220367

open OMA.S_mo_220367

private theorem sum_centered {n : ℕ} (hn : 1 ≤ n) (z : Fin n → E3) :
    (∑ i, (z i - centroid z)) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    centroid, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn', one_smul, sub_self]

private theorem cost_decomposition {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3)
    (W : Submodule ℝ E3) (R : E3 →ₗ[ℝ] E3) (v : E3) (hv : v ∈ W) :
    cost p q R v = rotCost W p q R +
      (n : ℝ) * ‖W.starProjection (centroid q - R (centroid p)) - v‖ ^ 2 := by
  let d (i : Fin n) := (q i - centroid q) - R (p i - centroid p)
  let r := centroid q - R (centroid p)
  have hd : ∑ i, d i = 0 := by
    change (∑ i, ((q i - centroid q) - R (p i - centroid p))) = 0
    rw [Finset.sum_sub_distrib, ← map_sum, sum_centered hn q, sum_centered hn p, map_zero, sub_zero]
  have hcross : ∑ i, (2 : ℝ) * inner ℝ (d i) (r - v) = 0 := by
    rw [← Finset.mul_sum, ← sum_inner, hd, inner_zero_left, mul_zero]
  have hsplit : ‖r - v‖ ^ 2 = ‖W.starProjection r - v‖ ^ 2 + ‖Wᗮ.starProjection r‖ ^ 2 := by
    have hp : W.starProjection v = v :=
      Submodule.starProjection_eq_self_iff.mpr hv
    have hperp : Wᗮ.starProjection v = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero hv
    simpa only [map_sub, hp, hperp, sub_zero] using
      W.norm_sq_eq_add_norm_sq_starProjection (r - v)
  calc
    cost p q R v = ∑ i, ‖d i + (r - v)‖ ^ 2 := by
      unfold cost
      apply Finset.sum_congr rfl
      intro i _
      congr 2
      simp only [d, r, map_sub]
      abel
    _ = (∑ i, ‖d i‖ ^ 2) + (n : ℝ) * ‖r - v‖ ^ 2 := by
      simp only [norm_add_sq_real, Finset.sum_add_distrib, hcross, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by
      change _ = ((∑ i, ‖d i‖ ^ 2) + (n : ℝ) * ‖Wᗮ.starProjection r‖ ^ 2) + _
      rw [hsplit]
      ring

private theorem minimum_iff {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3)
    (G : Set (E3 →ₗ[ℝ] E3)) (W : Submodule ℝ E3) (R : E3 →ₗ[ℝ] E3) (hR : R ∈ G)
    (v : E3) (hv : v ∈ W) :
    (∀ R' ∈ G, ∀ v' ∈ W, cost p q R v ≤ cost p q R' v') ↔
      (v = W.starProjection (centroid q - R (centroid p)) ∧
        ∀ R' ∈ G, rotCost W p q R ≤ rotCost W p q R') := by
  let opt (A : E3 →ₗ[ℝ] E3) := W.starProjection (centroid q - A (centroid p))
  have hopt (A : E3 →ₗ[ℝ] E3) : opt A ∈ W := W.starProjection_apply_mem _
  have hval (A : E3 →ₗ[ℝ] E3) : cost p q A (opt A) = rotCost W p q A := by
    rw [cost_decomposition hn p q W A _ (hopt A)]
    change _ + (n : ℝ) * ‖opt A - opt A‖ ^ 2 = _
    simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  change _ ↔ v = opt R ∧ _
  constructor
  · intro h
    have hle := h R hR (opt R) (hopt R)
    rw [cost_decomposition hn p q W R v hv, hval] at hle
    have heq : v = opt R := by
      by_contra hne
      have hpos : 0 < (n : ℝ) * ‖opt R - v‖ ^ 2 :=
        mul_pos hn' (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne h.symm))) 2)
      change rotCost W p q R + (n : ℝ) * ‖opt R - v‖ ^ 2 ≤ rotCost W p q R at hle
      linarith
    refine ⟨heq, fun A hA => ?_⟩
    simpa only [heq, hval] using h A hA (opt A) (hopt A)
  · rintro ⟨rfl, h⟩ A hA u hu
    rw [hval, cost_decomposition hn p q W A u hu]
    exact (h A hA).trans (le_add_of_nonneg_right (by positivity))

private noncomputable def rotation (θ : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun := rotZ θ
  map_add' x y := by
    ext i
    fin_cases i <;> simp [rotZ] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [rotZ] <;> ring

private theorem rotate_inner (θ : ℝ) (x y : E3) :
    inner ℝ (rotZ θ x) (rotZ θ y) = inner ℝ x y := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, rotZ]
  linear_combination (x 0 * y 0 + x 1 * y 1) * Real.sin_sq_add_cos_sq θ

private theorem rotate_inverse (θ : ℝ) (x : E3) : rotZ θ (rotZ (-θ) x) = x := by
  ext i
  fin_cases i
  · simp [rotZ, Real.cos_neg, Real.sin_neg]
    linear_combination x 0 * Real.sin_sq_add_cos_sq θ
  · simp [rotZ, Real.cos_neg, Real.sin_neg]
    linear_combination x 1 * Real.sin_sq_add_cos_sq θ
  · rfl

private theorem projection_commutes (W : Submodule ℝ E3)
    (hW : ∀ θ w, w ∈ W → rotZ θ w ∈ W) (θ : ℝ) (x : E3) :
    W.starProjection (rotZ θ x) = rotZ θ (W.starProjection x) := by
  apply W.eq_starProjection_of_mem_of_inner_eq_zero (hW θ _ (W.starProjection_apply_mem _))
  intro w hw
  have hsub : rotZ θ x - rotZ θ (W.starProjection x) =
      rotZ θ (x - W.starProjection x) := ((rotation θ).map_sub _ _).symm
  rw [hsub, ← rotate_inverse θ w, rotate_inner]
  exact W.starProjection_inner_eq_zero x _ (hW (-θ) w hw)

private theorem projected_cost {n : ℕ} (p q : Fin n → E3) (W : Submodule ℝ E3)
    (hW : ∀ θ w, w ∈ W → rotZ θ w ∈ W) (θ : ℝ) :
    cost p q (rotZ θ) (W.starProjection (centroid q - rotZ θ (centroid p))) =
      ∑ i, ‖shifted W q i - rotZ θ (shifted W p i)‖ ^ 2 := by
  unfold cost
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  unfold shifted
  rw [map_sub, projection_commutes W hW]
  rw [show rotZ θ (p i - W.starProjection (centroid p)) =
    rotZ θ (p i) - rotZ θ (W.starProjection (centroid p)) from (rotation θ).map_sub _ _]
  abel

private theorem rotate_expansion (θ : ℝ) (x y : E3) :
    ‖y - rotZ θ x‖ ^ 2 = (‖y‖ ^ 2 + ‖x‖ ^ 2 - 2 * x 2 * y 2) -
      2 * (Real.cos θ * (x 0 * y 0 + x 1 * y 1) +
        Real.sin θ * (x 0 * y 1 - x 1 * y 0)) := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, rotZ]
  linear_combination ((x 0)^2 + (x 1)^2) * Real.sin_sq_add_cos_sq θ

private theorem angle_iff (a b θ : ℝ) :
    (∀ ψ : ℝ, Real.cos ψ * a + Real.sin ψ * b ≤ Real.cos θ * a + Real.sin θ * b) ↔
    ((a, b) ≠ (0, 0) → ∃ k : ℤ, θ = Complex.arg ((a : ℂ) + (b : ℂ) * Complex.I) +
      (k : ℝ) * (2 * Real.pi)) := by
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  by_cases hab : (a, b) = (0, 0)
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := Prod.mk.inj hab
    simp
  have hz : z ≠ 0 := by
    intro hz
    apply hab
    have ha := congrArg Complex.re hz
    have hb := congrArg Complex.im hz
    simpa [z] using And.intro ha hb
  have hcoeff (x : ℝ) : Real.cos x * a + Real.sin x * b = ‖z‖ * Real.cos (x - z.arg) := by
    have ha : ‖z‖ * Real.cos z.arg = a := by simp [z]
    have hb : ‖z‖ * Real.sin z.arg = b := by simp [z]
    rw [← ha, ← hb, Real.cos_sub]
    ring
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  simp only [hcoeff, mul_le_mul_iff_right₀ hpos]
  change (∀ ψ, Real.cos (ψ - z.arg) ≤ Real.cos (θ - z.arg)) ↔ _
  constructor
  · intro h _
    have hmax := h z.arg
    rw [sub_self, Real.cos_zero] at hmax
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp (le_antisymm (Real.cos_le_one _) hmax)
    exact ⟨k, by linarith⟩
  · intro h ψ
    obtain ⟨k, hk⟩ := h hab
    have hc := (Real.cos_eq_one_iff (θ - z.arg)).mpr ⟨k, by change θ = z.arg + _ at hk; linarith⟩
    rw [hc]
    exact Real.cos_le_one _

private theorem fixed_axis {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3) (W : Submodule ℝ E3)
    (hW : ∀ θ w, w ∈ W → rotZ θ w ∈ W) (θ : ℝ) (v : E3) (hv : v ∈ W) :
    (∀ ψ : ℝ, ∀ v' ∈ W, cost p q (rotZ θ) v ≤ cost p q (rotZ ψ) v') ↔
      (v = W.starProjection (centroid q - rotZ θ (centroid p)) ∧
        ((sumC W p q, sumS W p q) ≠ (0, 0) →
          ∃ k : ℤ, θ = Complex.arg ((sumC W p q : ℂ) + (sumS W p q : ℂ) * Complex.I) +
            (k : ℝ) * (2 * Real.pi))) := by
  let G := Set.range rotation
  have hR : rotation θ ∈ G := ⟨θ, rfl⟩
  have hminimum := minimum_iff hn p q G W (rotation θ) hR v hv
  change (∀ R' ∈ Set.range rotation, _) ↔ (_ ∧ ∀ R' ∈ Set.range rotation, _) at hminimum
  simp only [Set.forall_mem_range] at hminimum
  rw [show (∀ ψ : ℝ, ∀ u ∈ W, cost p q (rotZ θ) v ≤ cost p q (rotZ ψ) u) ↔ _ from hminimum]
  apply and_congr_right'
  have hval (ψ : ℝ) : rotCost W p q (rotation ψ) =
      (∑ i, (‖shifted W q i‖ ^ 2 + ‖shifted W p i‖ ^ 2 -
        2 * shifted W p i 2 * shifted W q i 2)) -
        2 * (Real.cos ψ * sumC W p q + Real.sin ψ * sumS W p q) := by
    let opt := W.starProjection (centroid q - rotZ ψ (centroid p))
    have h := cost_decomposition hn p q W (rotation ψ) opt (W.starProjection_apply_mem _)
    change cost p q (rotZ ψ) opt = rotCost W p q (rotation ψ) +
      (n : ℝ) * ‖opt - opt‖ ^ 2 at h
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
    rw [← h, projected_cost p q W hW]
    simp only [rotate_expansion, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, sumC, sumS]
  simp only [hval, sub_le_sub_iff_left, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  exact angle_iff _ _ _

end OMA.P_mo_220367

theorem OMA.solution : type_of% @OMA.S_mo_220367.main := by
  exact ⟨@OMA.P_mo_220367.minimum_iff, @OMA.P_mo_220367.fixed_axis⟩
