import OMAStatements.S_arxiv_2506_20778
import Mathlib

namespace OMA.P_arxiv_2506_20778

theorem sum_two {L : Type*} [Field L] {d : ℕ} (g : Fin d → L) (i i' : Fin d) (u v : L) :
    ∑ k, g k * ((1 + if k = i then u else 0) * (1 + if k = i' then v else 0)) =
      (∑ k, g k) + u * g i + v * g i' + (if i = i' then u * v * g i else 0) := by
  have h : ∀ k, g k * ((1 + if k = i then u else 0) * (1 + if k = i' then v else 0)) =
      g k + (if k = i then u * g i else 0) + (if k = i' then v * g i' else 0) +
        (if k = i then (if i = i' then u * v * g i else 0) else 0) := by
    intro k
    by_cases h1 : k = i <;> by_cases h2 : k = i'
    · subst h1; subst h2; simp; ring
    · subst h1; simp [h2]; ring
    · subst h2; simp [h1, Ne.symm h1]; ring
    · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun k _ => h k)]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sum_one {L : Type*} [Field L] {d : ℕ} (k l : Fin d) (u v : L) :
    ∑ i, (1 + if k = i then u else 0) * (1 + if l = i then v else 0) =
      (d : L) + u + v + (if k = l then u * v else 0) := by
  have h : ∀ i, (1 + if k = i then u else 0) * (1 + if l = i then v else 0) =
      1 + (if k = i then u else 0) + (if l = i then v else 0) +
        (if k = i then (if k = l then u * v else 0) else 0) := by
    intro i
    by_cases h1 : k = i <;> by_cases h2 : l = i
    · subst h1; subst h2; simp; ring
    · subst h1; simp [h2, Ne.symm h2]
    · subst h2; simp [h1]
    · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun i _ => h i)]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end OMA.P_arxiv_2506_20778

open OMA.P_arxiv_2506_20778 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20778.main := by
  intro K L _ _ _ hK ι hι _ conj hconj d hd H hH hHH
  set w : L := -2 * (1 + ι) with hw
  set w' : L := -2 * (1 - ι) with hw'
  have h2K : (2 : K) ≠ 0 := by
    have := hK 1
    intro h; apply this; linear_combination h
  have h5K : (5 : K) ≠ 0 := by
    have := hK 2
    intro h; apply this; linear_combination h
  have h8K : (8 : K) ≠ 0 := by
    intro h; apply h2K
    have : (2 : K) ^ 3 = 0 := by linear_combination h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hAinj : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have h8L : (8 : L) ≠ 0 := by
    intro h; apply h8K; apply hAinj; rw [map_ofNat, map_zero]; exact h
  have h5L : (5 : L) ≠ 0 := by
    intro h; apply h5K; apply hAinj; rw [map_ofNat, map_zero]; exact h
  have hdL : (d : L) = 8 := by
    have : algebraMap K L (d : K) = algebraMap K L 8 := by rw [hd]
    rw [map_natCast, map_ofNat] at this
    exact this
  have hι2 : ι ^ 2 + 1 = 0 := hι
  -- conjugation of entries
  have hc : ∀ (h : K) (k i : Fin d),
      conj (algebraMap K L h * (1 + if k = i then w else 0)) = algebraMap K L h * (1 + if k = i then w' else 0) := by
    intro h k i
    rw [map_mul, map_add, map_one, AlgEquiv.commutes]
    split_ifs
    · rw [hw, hw', map_mul, map_neg, map_add, map_one, hconj, map_ofNat]; ring
    · rw [map_zero]
  -- squares of entries
  have hsq : ∀ k j, algebraMap K L (H k j) * algebraMap K L (H k j) = 1 := by
    intro k j
    rw [← map_mul, ← sq, hH, map_one]
  -- column orthogonality
  have hcol : ∀ j j', ∑ k, algebraMap K L (H k j) * algebraMap K L (H k j') = if j = j' then 8 else 0 := by
    intro j j'
    have e := congrFun (congrFun hHH j) j'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      hd] at e
    have := congrArg (algebraMap K L) e
    rw [map_sum] at this
    simp only [map_mul] at this
    rw [this]
    split_ifs <;> simp <;> exact map_ofNat (algebraMap K L) 8
  -- row orthogonality
  have hHHt : H * H.transpose = (8 : K) • 1 := by
    have h1 : ((8 : K)⁻¹ • H.transpose) * H = 1 := by
      rw [Matrix.smul_mul, hHH, hd, smul_smul, inv_mul_cancel₀ h8K, one_smul]
    have h2 := mul_eq_one_comm.mp h1
    rw [Matrix.mul_smul] at h2
    have h3 := congrArg (fun M => (8 : K) • M) h2
    simp only [smul_smul, mul_inv_cancel₀ h8K, one_smul] at h3
    exact h3
  have hrow : ∀ k l, ∑ j, algebraMap K L (H k j) * algebraMap K L (H l j) = if k = l then 8 else 0 := by
    intro k l
    have e := congrFun (congrFun hHHt k) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply] at e
    have := congrArg (algebraMap K L) e
    rw [map_sum] at this
    simp only [map_mul] at this
    rw [this]
    split_ifs <;> simp <;> exact map_ofNat (algebraMap K L) 8
  have hww' : w' * w = 8 := by
    simp only [hw, hw']; linear_combination (-4) * hι2
  have hwsum : w' + w = -4 := by simp only [hw, hw']; ring
  have hsq2 : w ^ 2 + w' ^ 2 = 0 := by
    simp only [hw, hw']; linear_combination 8 * hι2
  -- the form between two vectors
  have hform : ∀ i j i' j' : Fin d,
      OMA.S_arxiv_2506_20778.form conj
        (fun k => algebraMap K L (H k j) * (1 + if k = i then w else 0))
        (fun k => algebraMap K L (H k j') * (1 + if k = i' then w else 0)) =
      (if j = j' then 8 else 0) + w' * (algebraMap K L (H i j) * algebraMap K L (H i j')) +
        w * (algebraMap K L (H i' j) * algebraMap K L (H i' j')) +
        (if i = i' then w' * w * (algebraMap K L (H i j) * algebraMap K L (H i j')) else 0) := by
    intro i j i' j'
    unfold OMA.S_arxiv_2506_20778.form
    simp only [hc]
    have : ∀ k, algebraMap K L (H k j) * (1 + (if k = i then w' else 0)) *
        (algebraMap K L (H k j') * (1 + if k = i' then w else 0)) =
        (algebraMap K L (H k j) * algebraMap K L (H k j')) *
          ((1 + (if k = i then w' else 0)) * (1 + if k = i' then w else 0)) := by
      intro k; ring
    rw [Finset.sum_congr rfl (fun k _ => this k), sum_two, hcol]
  have h1w : 1 + w ≠ 0 := by
    intro h
    apply h5L
    have : (1 + w) * (1 + w') = 5 := by linear_combination hwsum + hww'
    rw [h, zero_mul] at this
    exact this.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    apply h2K
    have : (2 : K) ^ 7 = 0 := by linear_combination h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  · simp [Fintype.card_prod, sq]
  · rintro ⟨i, j⟩
    simp only [hform, hsq, if_true, eq_self_iff_true, ite_true, map_ofNat]
    linear_combination hwsum + hww'
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    simp only [hform, map_ofNat]
    by_cases hii : i = i'
    · subst hii
      have hjj : j ≠ j' := by intro h; apply hne; rw [h]
      simp only [hjj, Ne.symm hjj, if_false, if_true, eq_self_iff_true, ite_true, ite_false]
      have ha := hsq i j
      have hb := hsq i j'
      linear_combination
        ((w' + w + w' * w + 4) * (algebraMap K L (H i j) * algebraMap K L (H i j')) * (algebraMap K L (H i j') * algebraMap K L (H i j))) * hwsum +
        ((w' + w + w' * w + 4) * (algebraMap K L (H i j) * algebraMap K L (H i j')) * (algebraMap K L (H i j') * algebraMap K L (H i j))) * hww' +
        16 * algebraMap K L (H i j) * algebraMap K L (H i j) * hb + 16 * ha
    · simp only [hii, Ne.symm hii, if_false, ite_false]
      by_cases hjj : j = j'
      · subst hjj
        simp only [if_true, eq_self_iff_true, ite_true, hsq]
        linear_combination (8 + w' + w + 4) * hwsum
      · simp only [hjj, Ne.symm hjj, if_false, ite_false]
        have hxx := hsq i j
        have hyy := hsq i j'
        have hzz := hsq i' j
        have htt := hsq i' j'
        linear_combination
          (algebraMap K L (H i j) * algebraMap K L (H i j') * algebraMap K L (H i' j) * algebraMap K L (H i' j')) * hsq2 +
          (algebraMap K L (H i j) * algebraMap K L (H i j) * algebraMap K L (H i j') * algebraMap K L (H i j') +
            algebraMap K L (H i' j) * algebraMap K L (H i' j) * algebraMap K L (H i' j') * algebraMap K L (H i' j')) * hww' +
          8 * algebraMap K L (H i j) * algebraMap K L (H i j) * hyy + 8 * hxx +
          8 * algebraMap K L (H i' j) * algebraMap K L (H i' j) * htt + 8 * hzz
  · ext k l
    simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, hc,
      smul_eq_mul]
    rw [Fintype.sum_prod_type]
    have e : ∀ i, ∑ j, algebraMap K L (H k j) * (1 + (if k = i then w else 0)) *
        (algebraMap K L (H l j) * (1 + if l = i then w' else 0)) =
        (∑ j, algebraMap K L (H k j) * algebraMap K L (H l j)) *
          ((1 + (if k = i then w else 0)) * (1 + if l = i then w' else 0)) := by
      intro i
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp only [e, hrow]
    rw [← Finset.mul_sum, sum_one, hdL]
    by_cases hkl : k = l
    · subst hkl
      simp only [if_true, eq_self_iff_true, ite_true, map_ofNat, mul_one]
      linear_combination 8 * hwsum + 8 * hww'
    · simp [hkl]
  · rw [Submodule.eq_top_iff']
    intro v
    have hb : ∀ l : Fin d, (fun k : Fin d => if l = k then (1 : L) else 0) ∈
        Submodule.span L (Set.range (fun p : Fin d × Fin d => fun k =>
          algebraMap K L (H k p.2) * (1 + if k = p.1 then w else 0))) := by
      intro l
      have hcne : (8 : L) * (1 + w) ≠ 0 := mul_ne_zero h8L h1w
      have key : (fun k : Fin d => if l = k then (1 : L) else 0) =
          ((8 : L) * (1 + w))⁻¹ • ∑ j, algebraMap K L (H l j) • (fun k : Fin d =>
            algebraMap K L (H k (l, j).2) * (1 + if k = (l, j).1 then w else 0)) := by
        funext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have e2 : ∑ j, algebraMap K L (H l j) * (algebraMap K L (H k j) * (1 + if k = l then w else 0)) =
            (∑ j, algebraMap K L (H l j) * algebraMap K L (H k j)) * (1 + if k = l then w else 0) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [e2, hrow]
        by_cases hlk : l = k
        · subst hlk
          simp only [if_true, eq_self_iff_true, ite_true]
          rw [inv_mul_cancel₀ hcne]
        · simp [hlk, Ne.symm hlk]
      rw [key]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro j _
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨(l, j), rfl⟩
    rw [pi_eq_sum_univ v]
    apply Submodule.sum_mem
    intro l _
    apply Submodule.smul_mem
    exact hb l
