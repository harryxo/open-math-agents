import OMAStatements.S_mo_462586
import Mathlib

namespace OMA.P_mo_462586

open OMA.S_mo_462586

private theorem dft_convolution {p : ℕ} [NeZero p] (f g : ZMod p → ℂ) (k : ZMod p) :
    ZMod.dft (convolution f g) k = ZMod.dft f k * ZMod.dft g k := by
  let χ (x : ZMod p) : ℂ := ZMod.stdAddChar (-(x * k))
  have hχ (x y : ZMod p) : χ (x + y) = χ x * χ y := by
    simp [χ, add_mul, AddChar.map_add_eq_mul] <;> ac_rfl
  simp only [ZMod.dft_apply, smul_eq_mul, convolution]
  change (∑ x, χ x * ∑ y, f y * g (x - y)) =
    (∑ x, χ x * f x) * ∑ z, χ z * g z
  calc
    _ = ∑ x, ∑ y, χ x * (f y * g (x - y)) := by simp_rw [Finset.mul_sum]
    _ = ∑ y, ∑ x, χ x * (f y * g (x - y)) := Finset.sum_comm
    _ = ∑ y, ∑ z, (χ y * f y) * (χ z * g z) := by
      apply Finset.sum_congr rfl
      intro y _
      calc
        _ = ∑ z, χ (y + z) * (f y * g (y + z - y)) :=
          (Equiv.sum_comp (Equiv.addLeft y) (fun x => χ x * (f y * g (x - y)))).symm
        _ = ∑ z, (χ y * f y) * (χ z * g z) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [hχ, add_sub_cancel_left]
          ring
    _ = _ := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private theorem cast_convolution {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) :
    (fun x => ((convolution (R := ℝ) f g x : ℝ) : ℂ)) =
      convolution (fun x => (f x : ℂ)) (fun x => (g x : ℂ)) := by
  funext x
  simp only [convolution, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem transform_mass {p : ℕ} [NeZero p] (d : ZMod p → ℝ) :
    ZMod.dft (fun x => (d x : ℂ)) 0 = ((∑ x, d x : ℝ) : ℂ) := by
  rw [ZMod.dft_apply_zero, Complex.ofReal_sum]

theorem square_root_iff {p : ℕ} [NeZero p] (q : ZMod p → ℝ) :
    (∃ d : ZMod p → ℝ, IsDistribution d ∧ convolution d d = q) ↔
      ∃ roots : ZMod p → ℂ, roots 0 = 1 ∧
        (∀ k, roots k ^ 2 = ZMod.dft (fun x => (q x : ℂ)) k) ∧
        ∀ x, (ZMod.dft.symm roots x).im = 0 ∧ 0 ≤ (ZMod.dft.symm roots x).re := by
  constructor
  · rintro ⟨d, hd, hsquare⟩
    let f : ZMod p → ℂ := fun x => (d x : ℂ)
    refine ⟨ZMod.dft f, ?_, ?_, ?_⟩
    · rw [transform_mass d, hd.2, Complex.ofReal_one]
    · intro k
      rw [pow_two, ← dft_convolution f f k, ← cast_convolution d d, hsquare]
    · intro x
      rw [LinearEquiv.symm_apply_apply]
      exact ⟨by simp [f], by simpa [f] using hd.1 x⟩
  · rintro ⟨roots, hmass, hsquare, hreal⟩
    let d : ZMod p → ℝ := fun x => (ZMod.dft.symm roots x).re
    have hd : (fun x => (d x : ℂ)) = ZMod.dft.symm roots := by
      funext x
      apply Complex.ext
      · simp [d]
      · simpa using (hreal x).1.symm
    have hdft : ZMod.dft (fun x => (d x : ℂ)) = roots := by
      rw [hd, LinearEquiv.apply_symm_apply]
    refine ⟨d, ⟨fun x => (hreal x).2, ?_⟩, ?_⟩
    · apply Complex.ofReal_injective
      rw [← transform_mass d, hdft, hmass, Complex.ofReal_one]
    · have ht :
          ZMod.dft (convolution (fun x => (d x : ℂ)) (fun x => (d x : ℂ))) =
            ZMod.dft (fun x => (q x : ℂ)) := by
        funext k
        rw [dft_convolution, hdft, ← pow_two]
        exact hsquare k
      have h := ZMod.dft.injective ht
      rw [← cast_convolution d d] at h
      exact funext fun x => Complex.ofReal_injective (congrFun h x)

end OMA.P_mo_462586

theorem OMA.solution : type_of% @OMA.S_mo_462586.main := by
  intro p _ _ q _
  exact OMA.P_mo_462586.square_root_iff q
