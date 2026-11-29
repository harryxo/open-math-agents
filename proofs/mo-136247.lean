import OMAStatements.S_mo_136247
import Mathlib

namespace OMA.P_mo_136247

lemma decomp (ζ : ℂ) (hz : ζ ≠ 0) (S : Subalgebra ℤ ℂ) (hθ : ζ + ζ⁻¹ ∈ S) {x : ℂ}
    (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)) : ∃ a ∈ S, ∃ b ∈ S, x = a + b * ζ := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    exact ⟨0, S.zero_mem, 1, S.one_mem, by rw [hy]; ring⟩
  | algebraMap r =>
    exact ⟨algebraMap ℤ ℂ r, S.algebraMap_mem r, 0, S.zero_mem, by ring⟩
  | add y z _ _ hy hz' =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨c, hc, d, hd, rfl⟩ := hz'
    exact ⟨a + c, S.add_mem ha hc, b + d, S.add_mem hb hd, by ring⟩
  | mul y z _ _ hy hz' =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨c, hc, d, hd, rfl⟩ := hz'
    refine ⟨a * c - b * d, S.sub_mem (S.mul_mem ha hc) (S.mul_mem hb hd),
      a * d + b * c + b * d * (ζ + ζ⁻¹),
      S.add_mem (S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc)) (S.mul_mem (S.mul_mem hb hd) hθ),
      ?_⟩
    have h1 : ζ⁻¹ * ζ = 1 := inv_mul_cancel₀ hz
    linear_combination (-(b * d)) * h1

lemma real_of_mem (θ : ℂ) (hθ : θ.im = 0) {y : ℂ}
    (hy : y ∈ Algebra.adjoin ℤ ({θ} : Set ℂ)) : y.im = 0 := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    rw [hy]; exact hθ
  | algebraMap r => simp
  | add y z _ _ hy hz => simp [Complex.add_im, hy, hz]
  | mul y z _ _ hy hz => simp [Complex.mul_im, hy, hz]

end OMA.P_mo_136247

theorem OMA.solution : type_of% @OMA.S_mo_136247.main := by
  intro n hn ζ hζ x
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hnorm : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hζ.norm'_eq_one hn0]; norm_num
  have hz : ζ ≠ 0 := by
    intro h; rw [h] at hnorm; simp at hnorm
  have hθim : (ζ + ζ⁻¹).im = 0 := by
    rw [Complex.add_im, Complex.inv_im, hnorm]; ring
  have hinv : ζ⁻¹ ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) := by
    have hpow : ζ ^ (n - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hn]; exact hζ.pow_eq_one
    rw [← eq_inv_of_mul_eq_one_left hpow]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _
  have hθmem : ζ + ζ⁻¹ ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) :=
    Subalgebra.add_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) hinv
  constructor
  · rintro ⟨hx, hxim⟩
    obtain ⟨S, hSdef⟩ : ∃ S : Subalgebra ℤ ℂ, S = Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ) :=
      ⟨_, rfl⟩
    rw [← hSdef]
    have hθim' : ∀ y ∈ S, y.im = 0 := fun y hy =>
      OMA.P_mo_136247.real_of_mem _ hθim (by rw [← hSdef]; exact hy)
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      OMA.P_mo_136247.decomp ζ hz S
        (by rw [hSdef]; exact Algebra.subset_adjoin (Set.mem_singleton _)) hx
    have haim : a.im = 0 := hθim' a ha
    have hbim : b.im = 0 := hθim' b hb
    have key : b.re * ζ.im = 0 := by
      have := hxim
      rw [Complex.add_im, Complex.mul_im, haim, hbim] at this
      linarith
    rcases mul_eq_zero.mp key with hbre | hzim
    · have hb0 : b = 0 := Complex.ext hbre hbim
      rw [hb0, zero_mul, add_zero]; exact ha
    · have hre : ζ.re * ζ.re = 1 := by
        rw [Complex.normSq_apply, hzim, mul_zero, add_zero] at hnorm; exact hnorm
      have hfac : (ζ.re - 1) * (ζ.re + 1) = 0 := by linear_combination hre
      have hζS : ζ ∈ S := by
        rcases mul_eq_zero.mp hfac with h1 | h1
        · have : ζ = algebraMap ℤ ℂ 1 := by
            apply Complex.ext
            · simp; linarith
            · simp [hzim]
          rw [this]; exact S.algebraMap_mem 1
        · have : ζ = algebraMap ℤ ℂ (-1) := by
            apply Complex.ext
            · simp; linarith
            · simp [hzim]
          rw [this]; exact S.algebraMap_mem (-1)
      exact S.add_mem ha (S.mul_mem hb hζS)
  · intro hx
    refine ⟨Algebra.adjoin_le (Set.singleton_subset_iff.mpr hθmem) hx, ?_⟩
    exact OMA.P_mo_136247.real_of_mem _ hθim hx
