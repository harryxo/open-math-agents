import OMAStatements.S_mo_485209
import Mathlib

open OMA.S_mo_485209
open Set Filter MeasureTheory
open scoped Topology

namespace OMA.P_mo_485209

private theorem primitive_deriv {g : ℝ → ℂ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in 0..u, g s) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private theorem phase_deriv (Ω t : ℝ) :
    HasDerivAt (phase Ω) (Complex.I * (Real.cos (Ω * t) : ℂ)) t :=
  primitive_deriv (by fun_prop) t

private theorem phase_continuous (Ω : ℝ) : Continuous (phase Ω) :=
  continuous_iff_continuousAt.mpr fun t => (phase_deriv Ω t).continuousAt

private theorem phase_cancel (Ω t : ℝ) :
    Complex.exp (-phase Ω t) * Complex.exp (phase Ω t) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private theorem forcing_continuous (k : ℝ) : Continuous (forcing k) := by
  unfold forcing
  fun_prop

private theorem step_continuous (Ω Γ d k : ℝ) (n : ℕ) : Continuous (step Ω Γ d k n) := by
  have hphase := phase_continuous Ω
  have hforcing := forcing_continuous k
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      let q : ℝ → ℂ := fun s => Complex.exp (phase Ω s) *
        (forcing k s - (Γ : ℂ) * step Ω Γ d k n (s - d))
      have hq : Continuous q := by unfold q; fun_prop
      have hprimitive := intervalIntegral.continuous_primitive (μ := volume)
        (fun a b => hq.intervalIntegrable a b) 0
      change Continuous (fun t => Complex.exp (-phase Ω t) *
        ∫ s in 0..max t 0, q s)
      exact (Complex.continuous_exp.comp hphase.neg).mul
        (hprimitive.comp (continuous_id.max continuous_const))

private theorem step_stable (Ω Γ d k : ℝ) (hd : 0 < d) (n : ℕ) :
    ∀ t : ℝ, t ≤ (n : ℝ) * d → step Ω Γ d k (n + 1) t = step Ω Γ d k n t := by
  induction n with
  | zero =>
      intro t ht
      have ht0 : t ≤ 0 := by simpa using ht
      simp [step, max_eq_right ht0]
  | succ n ih =>
      intro t ht
      change Complex.exp (-phase Ω t) *
        (∫ s in 0..max t 0, Complex.exp (phase Ω s) *
          (forcing k s - (Γ : ℂ) * step Ω Γ d k (n + 1) (s - d))) =
        Complex.exp (-phase Ω t) *
        (∫ s in 0..max t 0, Complex.exp (phase Ω s) *
          (forcing k s - (Γ : ℂ) * step Ω Γ d k n (s - d)))
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (le_max_right t 0)] at hs
      have hs' : s ≤ ((n : ℝ) + 1) * d := hs.2.trans
        (max_le (by simpa using ht) (by positivity))
      dsimp only
      rw [ih (s - d) (by linarith)]

private theorem step_eq_of_le (Ω Γ d k : ℝ) (hd : 0 < d) {n m : ℕ}
    (hm : n ≤ m) {t : ℝ} (ht : t ≤ (n : ℝ) * d) :
    step Ω Γ d k m t = step Ω Γ d k n t := by
  induction hm with
  | refl => rfl
  | @step m hm ih =>
      refine (step_stable Ω Γ d k hd m t ?_).trans ih
      exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hd.le)

private theorem solution_eq_step (Ω Γ d k : ℝ) (hd : 0 < d) {n : ℕ}
    {t : ℝ} (ht : t ≤ (n : ℝ) * d) :
    solution Ω Γ d k t = step Ω Γ d k n t := by
  unfold solution
  rcases le_total n (⌈t / d⌉₊ + 1) with h | h
  · exact step_eq_of_le Ω Γ d k hd h ht
  · symm
    apply step_eq_of_le Ω Γ d k hd h
    exact (div_le_iff₀ hd).mp ((Nat.le_ceil (t / d)).trans (by push_cast; linarith))

private theorem solution_nonpos (Ω Γ d k : ℝ) (hd : 0 < d) {t : ℝ} (ht : t ≤ 0) :
    solution Ω Γ d k t = 0 := by
  rw [solution_eq_step Ω Γ d k hd (n := 0) (by simpa using ht)]
  rfl

private theorem weighted_primitive_deriv (Ω : ℝ) {q : ℝ → ℂ} (hq : Continuous q) (t : ℝ) :
    HasDerivAt
      (fun u => Complex.exp (-phase Ω u) * ∫ s in 0..u, Complex.exp (phase Ω s) * q s)
      (-(Complex.I * (Real.cos (Ω * t) : ℂ)) *
        (Complex.exp (-phase Ω t) * ∫ s in 0..t, Complex.exp (phase Ω s) * q s) + q t) t := by
  have hg : Continuous (fun s => Complex.exp (phase Ω s) * q s) :=
    (Complex.continuous_exp.comp (phase_continuous Ω)).mul hq
  let a := Complex.exp (-phase Ω t)
  let b := Complex.exp (phase Ω t)
  let c := -(Complex.I * (Real.cos (Ω * t) : ℂ))
  let v := ∫ s in 0..t, Complex.exp (phase Ω s) * q s
  have h : HasDerivAt
      (fun u => Complex.exp (-phase Ω u) * ∫ s in 0..u, Complex.exp (phase Ω s) * q s)
      ((a * c) * v + a * (b * q t)) t :=
    ((phase_deriv Ω t).neg.cexp).mul (primitive_deriv hg t)
  have hcancel : a * (b * q t) = q t := by
    change Complex.exp (-phase Ω t) * (Complex.exp (phase Ω t) * q t) = q t
    rw [← mul_assoc, phase_cancel, one_mul]
  have hvalue : (a * c) * v + a * (b * q t) = c * (a * v) + q t := by
    rw [hcancel]
    ring
  rw [hvalue] at h
  exact h

private theorem explicit_solves (Ω Γ d k : ℝ) (hd : 0 < d) :
    Solves Ω Γ d k (solution Ω Γ d k) := by
  refine ⟨solution_nonpos Ω Γ d k hd le_rfl, ?_⟩
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / d)
  have ht' : t < (n : ℝ) * d := (div_lt_iff₀ hd).mp hn
  let q : ℝ → ℂ := fun s => forcing k s - (Γ : ℂ) * step Ω Γ d k n (s - d)
  let F : ℝ → ℂ := fun u =>
    Complex.exp (-phase Ω u) * ∫ s in 0..u, Complex.exp (phase Ω s) * q s
  have hq : Continuous q := by
    have hstep := step_continuous Ω Γ d k n
    have hforcing := forcing_continuous k
    unfold q
    fun_prop
  have hlocal (u : ℝ) (hu : 0 ≤ u) (hu' : u < (n : ℝ) * d) :
      solution Ω Γ d k u = F u := by
    have hbound : u ≤ ((n + 1 : ℕ) : ℝ) * d :=
      hu'.le.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hd.le)
    rw [solution_eq_step Ω Γ d k hd hbound]
    change Complex.exp (-phase Ω u) *
      (∫ s in 0..max u 0, Complex.exp (phase Ω s) * q s) = F u
    rw [max_eq_left hu]
  have heq : solution Ω Γ d k =ᶠ[𝓝[Ici 0] t] F := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht')] with u hu hu'
    exact hlocal u hu hu'
  have hderiv := (weighted_primitive_deriv Ω hq t).hasDerivWithinAt (s := Ici 0)
  change HasDerivWithinAt F
    (-(Complex.I * (Real.cos (Ω * t) : ℂ)) * F t + q t) (Ici 0) t at hderiv
  have hdelay : (if d ≤ t then solution Ω Γ d k (t - d) else 0) =
      step Ω Γ d k n (t - d) := by
    have htd : t - d ≤ (n : ℝ) * d := by linarith
    rw [← solution_eq_step Ω Γ d k hd htd]
    split_ifs with h
    · rfl
    · exact (solution_nonpos Ω Γ d k hd (by linarith)).symm
  rw [hdelay]
  have htransport := hderiv.congr_of_eventuallyEq_of_mem heq ht
  rw [← hlocal t ht ht'] at htransport
  let v := -(Complex.I * (Real.cos (Ω * t) : ℂ)) * solution Ω Γ d k t
  have hvalue : v + q t =
      v - (Γ : ℂ) * step Ω Γ d k n (t - d) + forcing k t := by
    dsimp only [q]
    ring
  change HasDerivWithinAt (solution Ω Γ d k) (v + q t) (Ici 0) t at htransport
  rw [hvalue] at htransport
  exact htransport

private theorem integral_of_solution (Ω Γ d k : ℝ) {f : ℝ → ℂ}
    (hf : Solves Ω Γ d k f) (t : ℝ) (ht : 0 ≤ t) :
    f t = Complex.exp (-phase Ω t) *
      ∫ s in 0..t, Complex.exp (phase Ω s) *
        (forcing k s - (Γ : ℂ) * f (max (s - d) 0)) := by
  let G : ℝ → ℂ := fun s => Complex.exp (phase Ω s) * f s
  let g : ℝ → ℂ := fun s => Complex.exp (phase Ω s) *
    (forcing k s - (Γ : ℂ) * f (max (s - d) 0))
  have hfc : ContinuousOn f (Ici 0) := fun s hs => (hf.2 s hs).continuousWithinAt
  have hphase := phase_continuous Ω
  have hforce := forcing_continuous k
  have hhistory : Continuous (fun s : ℝ => f (max (s - d) 0)) :=
    hfc.comp_continuous (by fun_prop) (fun s => le_max_right (s - d) 0)
  have hgc : Continuous g :=
    (Complex.continuous_exp.comp hphase).mul (hforce.sub (continuous_const.mul hhistory))
  have hGc : ContinuousOn G (Ici 0) :=
    (Complex.continuous_exp.comp hphase).continuousOn.mul hfc
  have hG' (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt G (g s) (Ici 0) s := by
    have hdelay : (if d ≤ s then f (s - d) else 0) = f (max (s - d) 0) := by
      split_ifs with h
      · rw [max_eq_left (sub_nonneg.mpr h)]
      · rw [max_eq_right (by linarith : s - d ≤ 0), hf.1]
    have hd := hf.2 s hs
    rw [hdelay] at hd
    let a := Complex.exp (phase Ω s)
    let c := Complex.I * (Real.cos (Ω * s) : ℂ)
    let v := (Γ : ℂ) * f (max (s - d) 0)
    have h : HasDerivWithinAt G
        ((a * c) * f s + a * (-c * f s - v + forcing k s)) (Ici 0) s :=
      (phase_deriv Ω s).cexp.hasDerivWithinAt.mul hd
    have hvalue : (a * c) * f s + a * (-c * f s - v + forcing k s) =
        a * (forcing k s - v) := by ring
    rw [hvalue] at h
    exact h
  have hint : (∫ s in 0..t, g s) = G t - G 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (hGc.mono fun s hs => hs.1) _ (hgc.intervalIntegrable _ _)
    intro s hs
    exact (hG' s hs.1.le).mono (fun u hu => hs.1.le.trans hu.le)
  have hG0 : G 0 = 0 := by simp [G, hf.1]
  rw [show (∫ s in 0..t, Complex.exp (phase Ω s) *
      (forcing k s - (Γ : ℂ) * f (max (s - d) 0))) = G t - G 0 from hint,
    hG0, sub_zero]
  change f t = Complex.exp (-phase Ω t) * (Complex.exp (phase Ω t) * f t)
  rw [← mul_assoc, phase_cancel, one_mul]

private theorem arbitrary_eq_step (Ω Γ d k : ℝ) (hd : 0 < d) {f : ℝ → ℂ}
    (hf : Solves Ω Γ d k f) (n : ℕ) :
    ∀ t ≤ (n : ℝ) * d, f (max t 0) = step Ω Γ d k n t := by
  induction n with
  | zero =>
      intro t ht
      have ht0 : t ≤ 0 := by simpa using ht
      simp [step, max_eq_right ht0, hf.1]
  | succ n ih =>
      intro t ht
      by_cases ht0 : 0 ≤ t
      · change f (max t 0) = Complex.exp (-phase Ω t) *
          ∫ s in 0..max t 0, Complex.exp (phase Ω s) *
            (forcing k s - (Γ : ℂ) * step Ω Γ d k n (s - d))
        rw [max_eq_left ht0, integral_of_solution Ω Γ d k hf t ht0]
        congr 1
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht0] at hs
        have hs' : s ≤ ((n : ℝ) + 1) * d := hs.2.trans (by simpa using ht)
        dsimp only
        rw [ih (s - d) (by linarith)]
      · have ht0' : t ≤ 0 := le_of_not_ge ht0
        simp [step, max_eq_right ht0', hf.1]

theorem solve (Ω Γ d k : ℝ) (hd : 0 < d) :
    Solves Ω Γ d k (solution Ω Γ d k) ∧
      ∀ f, Solves Ω Γ d k f → Set.EqOn f (solution Ω Γ d k) (Ici 0) := by
  refine ⟨explicit_solves Ω Γ d k hd, ?_⟩
  intro f hf t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / d)
  have ht' := ((div_lt_iff₀ hd).mp hn).le
  rw [solution_eq_step Ω Γ d k hd ht']
  simpa [max_eq_left (show 0 ≤ t from ht)] using arbitrary_eq_step Ω Γ d k hd hf n t ht'

end OMA.P_mo_485209

theorem OMA.solution : type_of% @OMA.S_mo_485209.main := by
  exact OMA.P_mo_485209.solve
