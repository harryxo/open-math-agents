import OMAStatements.S_mo_338328
import Mathlib

-- Credit: harryxo

namespace OMA.P_mo_338328

open Filter Set OMA.S_mo_338328
open scoped Topology

private def rationals : Set ℝ := Set.range (fun r : ℚ => (r : ℝ))

private noncomputable def rationalIndicator (x : ℝ) : ℝ := by
  classical
  exact if x ∈ rationals then 1 else 0

-- Each argument of the recurrence is a fractional linear map with rational coefficients.
private theorem fractional_mem (a b : ℚ) (ha : a ≠ 0) (x : ℝ)
    (hx : 1 + (b : ℝ) * x ≠ 0) :
    (a : ℝ) * x / (1 + (b : ℝ) * x) ∈ rationals ↔ x ∈ rationals := by
  constructor
  · rintro ⟨r, hr⟩
    change (r : ℝ) = (a : ℝ) * x / (1 + (b : ℝ) * x) at hr
    have hmul : x * ((a : ℝ) - (b : ℝ) * (r : ℝ)) = (r : ℝ) := by
      linear_combination (div_eq_iff hx).mp hr.symm
    have hden : (a : ℝ) - (b : ℝ) * (r : ℝ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmul
      rw [← hmul, mul_zero, sub_zero] at h
      exact (by exact_mod_cast ha : (a : ℝ) ≠ 0) h
    refine ⟨r / (a - b * r), ?_⟩
    change ((r / (a - b * r) : ℚ) : ℝ) = x
    push_cast
    exact ((eq_div_iff hden).mpr hmul).symm
  · rintro ⟨r, rfl⟩
    refine ⟨a * r / (1 + b * r), ?_⟩
    change ((a * r / (1 + b * r) : ℚ) : ℝ) = (a : ℝ) * (r : ℝ) / (1 + (b : ℝ) * (r : ℝ))
    push_cast
    rfl

private theorem solves : Solves (5 / 4 : ℝ) rationalIndicator rationalIndicator := by
  classical
  refine ⟨fun _ _ => rfl, ?_⟩
  intro x hx
  have h₀ : (5 / 4 : ℝ) * x ∈ rationals ↔ x ∈ rationals := by
    simpa using fractional_mem (5 / 4) 0 (by norm_num) x (by norm_num)
  have hminus : (5 / 4 : ℝ) * x / (1 - x) ∈ rationals ↔ x ∈ rationals := by
    have hd : 1 + ((-1 : ℚ) : ℝ) * x ≠ 0 := by
      push_cast
      linarith [hx.2]
    simpa [sub_eq_add_neg] using fractional_mem (5 / 4) (-1) (by norm_num) x hd
  have hplus : (5 / 4 : ℝ) * x / (1 + x) ∈ rationals ↔ x ∈ rationals := by
    have hd : 1 + ((1 : ℚ) : ℝ) * x ≠ 0 := by
      push_cast
      linarith [hx.1]
    simpa using fractional_mem (5 / 4) 1 (by norm_num) x hd
  simp only [rationalIndicator, h₀, hminus, hplus]
  ring

private theorem frequently_on_right {s : Set ℝ} (hs : Dense s) :
    ∃ᶠ x in 𝓝[>] (0 : ℝ), x ∈ s := by
  rw [frequently_nhdsWithin_iff]
  apply mem_closure_iff_frequently.mp
  have h : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
  have h' := closure_minimal (hs.open_subset_closure_inter (t := Ioi (0 : ℝ)) isOpen_Ioi)
    isClosed_closure h
  change (0 : ℝ) ∈ closure (s ∩ Ioi (0 : ℝ))
  rwa [inter_comm]

private theorem no_limit : ¬ ∃ L : ℝ, Tendsto rationalIndicator (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hrat : Dense rationals := Rat.denseRange_cast
  have h₁ : L = 1 :=
    tendsto_nhds_unique_of_frequently_eq hL tendsto_const_nhds
      ((frequently_on_right hrat).mono fun x hx => by simp [rationalIndicator, hx])
  have h₀ : L = 0 :=
    tendsto_nhds_unique_of_frequently_eq hL tendsto_const_nhds
      ((frequently_on_right dense_irrational).mono fun x hx => by
        have hx' : x ∉ rationals := hx
        simp [rationalIndicator, hx'])
  exact zero_ne_one (h₀.symm.trans h₁)

end OMA.P_mo_338328

theorem OMA.solution : type_of% @OMA.S_mo_338328.main := by
  exact ⟨5 / 4, OMA.P_mo_338328.rationalIndicator, OMA.P_mo_338328.rationalIndicator,
    by norm_num, by norm_num, OMA.P_mo_338328.solves, OMA.P_mo_338328.no_limit⟩
