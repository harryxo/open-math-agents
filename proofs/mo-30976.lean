import OMAStatements.S_mo_30976
import Mathlib

namespace OMA.P_mo_30976

open Matrix OMA.S_mo_30976
open scoped Pointwise

private noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)
private noncomputable def cutFraction (n : ℕ) : ℝ := 2 / ((n : ℝ) + 1)
private noncomputable def shrink (n : ℕ) : ℝ := scale n * (1 - cutFraction n)

private theorem scale_pos {n : ℕ} (hn : 2 ≤ n) : 0 < scale n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold scale
  exact div_pos (by positivity) (by nlinarith)

private theorem shrink_pos {n : ℕ} (hn : 2 ≤ n) : 0 < shrink n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) + 1 := by positivity
  unfold shrink cutFraction
  exact mul_pos (scale_pos hn) (sub_pos.mpr ((div_lt_iff₀ hd).mpr (by linarith)))

private theorem scale_div_shrink {n : ℕ} (hn : 2 ≤ n) :
    scale n / shrink n = ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hplus : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hminus : ((n : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
  apply (div_eq_div_iff (ne_of_gt (shrink_pos hn)) hminus).mpr
  unfold shrink cutFraction
  field_simp [hplus]
  ring

variable {n : ℕ}

private abbrev q (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (S *ᵥ x)

private theorem self_dot_pos {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  simpa only [star_trivial] using (dotProduct_star_self_pos_iff.mpr hx)

private theorem symmetric_dot {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian)
    (x y : Fin n → ℝ) : x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  have hT : Sᵀ = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using hS.eq
  simpa only [hT] using (dotProduct_transpose_mulVec S x y)

private theorem square_div_le {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {a : Fin n → ℝ} (ha : a ≠ 0) (x : Fin n → ℝ) :
    (a ⬝ᵥ (S *ᵥ x)) ^ 2 / q S a ≤ q S x := by
  have hqa : 0 < q S a := by simpa only [q, star_trivial] using hS.dotProduct_mulVec_pos ha
  -- Subtract the projection of x along a in the inner product induced by S.
  let t := (a ⬝ᵥ (S *ᵥ x)) / q S a
  have h := hS.posSemidef.dotProduct_mulVec_nonneg (x - t • a)
  simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, symmetric_dot hS.1 x a] at h
  have he : q S x - 2 * t * (a ⬝ᵥ (S *ᵥ x)) + t ^ 2 * q S a =
      q S x - (a ⬝ᵥ (S *ᵥ x)) ^ 2 / q S a := by
    dsimp only [t]
    field_simp [ne_of_gt hqa]
    ring
  rw [← sub_nonneg, ← he]
  nlinarith only [h]

private theorem cut_action (S : Matrix (Fin n) (Fin n) ℝ) (a x : Fin n → ℝ) :
    cutUpdate S a *ᵥ x = scale n •
      (S *ᵥ x - (cutFraction n / q S a * (a ⬝ᵥ (S *ᵥ x))) • (S *ᵥ a)) := by
  simp only [cutUpdate, scale, cutFraction, q, smul_mulVec, sub_mulVec,
    ← mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul, smul_smul]

private theorem cut_hermitian {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian)
    (a : Fin n → ℝ) : (cutUpdate S a).IsHermitian := by
  have hT : Sᵀ = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using hS.eq
  change (cutUpdate S a)ᴴ = cutUpdate S a
  simp only [conjTranspose_eq_transpose_of_trivial, cutUpdate, transpose_smul, transpose_sub,
    transpose_mul, transpose_vecMulVec, hT, Matrix.mul_assoc]

private theorem cut_quad_bounds {S : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n)
    (hS : S.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0) (x : Fin n → ℝ) :
    shrink n * q S x ≤ q (cutUpdate S a) x ∧ q (cutUpdate S a) x ≤ scale n * q S x := by
  have hqa : 0 < q S a := by simpa only [q, star_trivial] using hS.dotProduct_mulVec_pos ha
  have hfrac : 0 ≤ cutFraction n := by unfold cutFraction; positivity
  let r := (a ⬝ᵥ (S *ᵥ x)) ^ 2 / q S a
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hcut : q (cutUpdate S a) x = scale n * (q S x - cutFraction n * r) := by
    simp only [q, cut_action, dotProduct_smul, dotProduct_sub, smul_eq_mul,
      symmetric_dot hS.1 x a, r, div_eq_mul_inv]
    ring
  rw [hcut, shrink, mul_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (scale_pos hn).le
    have h := mul_le_mul_of_nonneg_left (square_div_le hS ha x) hfrac
    change cutFraction n * r ≤ cutFraction n * q S x at h
    linarith only [h]
  · apply mul_le_mul_of_nonneg_left _ (scale_pos hn).le
    exact sub_le_self _ (mul_nonneg hfrac hr)

private theorem run_quad_bounds {S : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n)
    (hS : S.PosDef) (a : ℕ → Fin n → ℝ) (ha : ∀ k, a k ≠ 0) (k : ℕ) :
    (shape S a k).PosDef ∧
      ∀ x, shrink n ^ k * q S x ≤ q (shape S a k) x ∧
        q (shape S a k) x ≤ scale n ^ k * q S x := by
  induction k with
  | zero => simpa only [shape, pow_zero, one_mul] using
      (show S.PosDef ∧ ∀ x, q S x ≤ q S x ∧ q S x ≤ q S x from
        ⟨hS, fun _ => ⟨le_rfl, le_rfl⟩⟩)
  | succ k ih =>
    rw [shape]
    have hcut := cut_quad_bounds hn ih.1 (ha k)
    refine ⟨PosDef.of_dotProduct_mulVec_pos (cut_hermitian ih.1.1 _) ?_, fun x => ?_⟩
    · intro x hx
      have hpos : 0 < q (shape S a k) x := by
        simpa only [q, star_trivial] using ih.1.dotProduct_mulVec_pos hx
      simpa only [q, star_trivial] using (mul_pos (shrink_pos hn) hpos).trans_le (hcut x).1
    · rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact ⟨(mul_le_mul_of_nonneg_left (ih.2 x).1 (shrink_pos hn).le).trans (hcut x).1,
        (hcut x).2.trans (mul_le_mul_of_nonneg_left (ih.2 x).2 (scale_pos hn).le)⟩

private theorem spectrum_nonempty [Nonempty (Fin n)] {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) : (spectrum ℝ S).Nonempty := by
  rw [hS.spectrum_real_eq_range_eigenvalues]
  exact Set.range_nonempty _

private theorem spectrum_inf_pos [Nonempty (Fin n)] {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : 0 < sInf (spectrum ℝ S) := by
  have hmem := (spectrum_nonempty hS.1).csInf_mem S.finite_real_spectrum
  rw [hS.1.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [hS.1.spectrum_real_eq_range_eigenvalues, ← hi]
  exact hS.eigenvalues_pos i

private theorem quad_spectrum_bounds {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) (x : Fin n → ℝ) :
    sInf (spectrum ℝ S) * (x ⬝ᵥ x) ≤ q S x ∧
      q S x ≤ sSup (spectrum ℝ S) * (x ⬝ᵥ x) := by
  let l := sInf (spectrum ℝ S)
  let u := sSup (spectrum ℝ S)
  have hL : (S - l • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    apply posSemidef_iff_isHermitian_and_spectrum_nonneg.mpr
    refine ⟨hS.sub (by simp [IsHermitian, conjTranspose_eq_transpose_of_trivial]), ?_⟩
    intro z hz
    rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.sub_singleton_eq] at hz
    obtain ⟨v, hv, r, hr, rfl⟩ := Set.mem_sub.mp hz
    rw [Set.mem_singleton_iff.mp hr]
    exact sub_nonneg.mpr (csInf_le S.finite_real_spectrum.bddBelow hv)
  have hU : (u • (1 : Matrix (Fin n) (Fin n) ℝ) - S).PosSemidef := by
    apply posSemidef_iff_isHermitian_and_spectrum_nonneg.mpr
    refine ⟨(show (u • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian by
      simp [IsHermitian, conjTranspose_eq_transpose_of_trivial]).sub hS, ?_⟩
    intro z hz
    rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq] at hz
    obtain ⟨r, hr, v, hv, rfl⟩ := Set.mem_sub.mp hz
    rw [Set.mem_singleton_iff.mp hr]
    exact sub_nonneg.mpr (le_csSup S.finite_real_spectrum.bddAbove hv)
  have hl := hL.dotProduct_mulVec_nonneg x
  have hu := hU.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hl hu
  exact ⟨sub_nonneg.mp hl, sub_nonneg.mp hu⟩

private theorem spectrum_in_interval {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) {l u : ℝ}
    (h : ∀ x, l * (x ⬝ᵥ x) ≤ q S x ∧ q S x ≤ u * (x ⬝ᵥ x)) :
    spectrum ℝ S ⊆ Set.Icc l u := by
  rw [hS.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  let x : Fin n → ℝ := hS.eigenvectorBasis i
  have hx : x ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hS.eigenvectorBasis.orthonormal.ne_zero i)
  have hpos := self_dot_pos hx
  have h' := h x
  change l * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) ∧ x ⬝ᵥ (S *ᵥ x) ≤ u * (x ⬝ᵥ x) at h'
  have he : S *ᵥ x = hS.eigenvalues i • x := hS.mulVec_eigenvectorBasis i
  rw [he, dotProduct_smul, smul_eq_mul] at h'
  exact ⟨le_of_mul_le_mul_right h'.1 hpos, le_of_mul_le_mul_right h'.2 hpos⟩

private theorem run_spectrum_bounds {S : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n)
    (hS : S.PosDef) (a : ℕ → Fin n → ℝ) (ha : ∀ k, a k ≠ 0) (k : ℕ) :
    (shape S a k).PosDef ∧ spectrum ℝ (shape S a k) ⊆
      Set.Icc (shrink n ^ k * sInf (spectrum ℝ S)) (scale n ^ k * sSup (spectrum ℝ S)) := by
  obtain ⟨hpos, hrun⟩ := run_quad_bounds hn hS a ha k
  refine ⟨hpos, spectrum_in_interval hpos.1 fun x => ?_⟩
  have hq := quad_spectrum_bounds hS.1 x
  rw [mul_assoc, mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left hq.1 (pow_nonneg (shrink_pos hn).le k)).trans (hrun x).1,
    (hrun x).2.trans (mul_le_mul_of_nonneg_left hq.2 (pow_nonneg (scale_pos hn).le k))⟩

private theorem orthogonal_vector (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : a ≠ 0) :
    ∃ b : Fin n → ℝ, b ≠ 0 ∧ a ⬝ᵥ b = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := exists_ne i
  let b : Fin n → ℝ := Pi.single i (-a j) + Pi.single j (a i)
  refine ⟨b, ?_, ?_⟩
  · intro hz
    have h := congrFun hz j
    exact hi (by simpa [b, Pi.single_eq_of_ne hj] using h)
  · simp [b, dotProduct_add, dotProduct_single, mul_comm]

private theorem eigenvalues_fixed_run (hn : 2 ≤ n) {a b : Fin n → ℝ}
    (ha : a ≠ 0) (hab : a ⬝ᵥ b = 0) (k : ℕ) :
    shape 1 (fun _ => a) k *ᵥ a = shrink n ^ k • a ∧
    shape 1 (fun _ => a) k *ᵥ b = scale n ^ k • b := by
  induction k with
  | zero => simp [shape]
  | succ k ih =>
    let S := shape 1 (fun _ => a) k
    have hS : S.PosDef := (run_quad_bounds hn PosDef.one (fun _ => a) (fun _ => ha) k).1
    have hqa : q S a ≠ 0 := ne_of_gt (by
      simpa only [q, star_trivial] using hS.dotProduct_mulVec_pos ha)
    have horth : a ⬝ᵥ (S *ᵥ b) = 0 := by
      rw [show S *ᵥ b = scale n ^ k • b from ih.2, dotProduct_smul, hab, smul_zero]
    change cutUpdate S a *ᵥ a = _ ∧ cutUpdate S a *ᵥ b = _
    constructor
    · rw [cut_action, ← show q S a = a ⬝ᵥ (S *ᵥ a) from rfl,
        div_mul_cancel₀ _ hqa, show S *ᵥ a = shrink n ^ k • a from ih.1,
        smul_smul, ← sub_smul, smul_smul, pow_succ', shrink]
      congr 1
      ring
    · rw [cut_action, horth, mul_zero, zero_smul, sub_zero,
        show S *ᵥ b = scale n ^ k • b from ih.2, smul_smul, pow_succ']

private theorem eigenvalue_mem {S : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ}
    {r : ℝ} (hv : v ≠ 0) (h : S *ᵥ v = r • v) : r ∈ spectrum ℝ S := by
  rw [spectrum.mem_iff]
  intro hu
  have hz : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) r - S) *ᵥ v = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, h, sub_self]
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at hz
  apply hv
  calc
    v = ((↑u⁻¹ * ↑u : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v := by simp
    _ = 0 := by rw [← mulVec_mulVec, hz, mulVec_zero]

private theorem condition_bound (hn : 2 ≤ n) :
    (∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef → ∀ a : ℕ → Fin n → ℝ,
      (∀ k, a k ≠ 0) → ∀ k,
      condNum (shape S a k) ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k * condNum S) ∧
    (∀ a : Fin n → ℝ, a ≠ 0 → ∀ k,
      condNum (shape 1 (fun _ => a) k) = (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro S hS a ha k
    obtain ⟨hpos, hbounds⟩ := run_spectrum_bounds hn hS a ha k
    have hne := spectrum_nonempty hpos.1
    have hl := le_csInf hne (fun r hr => (hbounds hr).1)
    have hu := csSup_le hne (fun r hr => (hbounds hr).2)
    have hlpos : 0 < shrink n ^ k * sInf (spectrum ℝ S) :=
      mul_pos (pow_pos (shrink_pos hn) k) (spectrum_inf_pos hS)
    have hupos : 0 ≤ scale n ^ k * sSup (spectrum ℝ S) := by
      apply mul_nonneg (pow_nonneg (scale_pos hn).le k)
      have hmem := (spectrum_nonempty hS.1).csInf_mem S.finite_real_spectrum
      exact (spectrum_inf_pos hS).le.trans (le_csSup S.finite_real_spectrum.bddAbove hmem)
    unfold condNum
    calc
      _ ≤ (scale n ^ k * sSup (spectrum ℝ S)) / (shrink n ^ k * sInf (spectrum ℝ S)) :=
        (div_le_div_of_nonneg_right hu (hlpos.le.trans hl)).trans
          (div_le_div_of_nonneg_left hupos hlpos hl)
      _ = _ := by rw [mul_div_mul_comm, ← div_pow, scale_div_shrink hn]
  · intro a ha k
    obtain ⟨b, hb, hab⟩ := orthogonal_vector hn ha
    have he := eigenvalues_fixed_run hn ha hab k
    obtain ⟨hpos, hbounds⟩ := run_spectrum_bounds hn
      (PosDef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef) (fun _ => a) (fun _ => ha) k
    rw [spectrum.one_eq, csInf_singleton, csSup_singleton, mul_one, mul_one] at hbounds
    have hl := eigenvalue_mem ha he.1
    have hu := eigenvalue_mem hb he.2
    have hmin : sInf (spectrum ℝ (shape 1 (fun _ => a) k)) = shrink n ^ k :=
      (csInf_le (finite_real_spectrum (A := shape 1 (fun _ => a) k)).bddBelow hl).antisymm
        (le_csInf ⟨_, hl⟩ (fun r hr => (hbounds hr).1))
    have hmax : sSup (spectrum ℝ (shape 1 (fun _ => a) k)) = scale n ^ k :=
      (csSup_le ⟨_, hu⟩ (fun r hr => (hbounds hr).2)).antisymm
        (le_csSup (finite_real_spectrum (A := shape 1 (fun _ => a) k)).bddAbove hu)
    rw [condNum, hmin, hmax, ← div_pow, scale_div_shrink hn]

end OMA.P_mo_30976

theorem OMA.solution : type_of% @OMA.S_mo_30976.main := by
  intro n hn
  exact OMA.P_mo_30976.condition_bound hn
