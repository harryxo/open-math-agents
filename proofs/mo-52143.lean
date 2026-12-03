import OMAStatements.S_mo_52143
import Mathlib

-- Credit: harryxo

theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by
  intro d₁ d₂ c hd₁ hd₂
  dsimp only
  have hden : d₁ + d₂ ≠ 0 := by positivity
  have quadratic (x y : ℝ) :
      HasDerivAt (fun t => c * (t ^ 2 + y ^ 2 - 1) / (2 * (d₁ + d₂)))
        (c * x / (d₁ + d₂)) x := by
    have hsquare : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h := ((((hsquare.add_const (y ^ 2)).sub_const 1).const_mul c).div_const
      (2 * (d₁ + d₂)))
    have hscale : c * (2 * x) / (2 * (d₁ + d₂)) = c * x / (d₁ + d₂) := by
      field_simp [hden] <;> ring
    rw [hscale] at h
    exact h
  have linear (x : ℝ) :
      HasDerivAt (fun t => c * t / (d₁ + d₂)) (c / (d₁ + d₂)) x := by
    simpa using ((hasDerivAt_id x).const_mul c).div_const (d₁ + d₂)
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    refine ⟨quadratic x y, ?_⟩
    simpa only [add_comm (x ^ 2)] using quadratic y x
  · intro x y
    refine ⟨?_, linear x, linear y⟩
    field_simp [hden] <;> ring
  · intro x y h
    simp [h]
