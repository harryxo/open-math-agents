import OMAStatements.S_mo_472302
import Mathlib

namespace OMA.P_mo_472302

open Set Filter MvPolynomial
open scoped Topology

noncomputable section

private abbrev Poly := MvPolynomial (Fin 2) ℚ
private abbrev Exponents := Fin 2 →₀ ℕ

private def curve (t : ℝ) : Fin 2 → ℝ := ![Real.exp t, Real.log 2 / t]

private def evaluation (p : Poly) (t : ℝ) : ℝ := aeval (curve t) p

private theorem evaluation_sum (p : Poly) (t : ℝ) :
    evaluation p t = ∑ d ∈ p.support,
      ((p.coeff d : ℚ) : ℝ) * (Real.exp t ^ d 0 * (Real.log 2 / t) ^ d 1) := by
  rw [evaluation, aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two, curve]

private theorem evaluation_analytic (p : Poly) :
    AnalyticOnNhd ℝ (evaluation p) (Ioi 0) := by
  intro t ht
  have ht' : t ≠ 0 := ne_of_gt ht
  have hdiv : AnalyticAt ℝ (fun x : ℝ => Real.log 2 / x) t :=
    analyticAt_const.div (analyticAt_id (𝕜 := ℝ) (z := t)) ht'
  rw [show evaluation p = fun t => ∑ d ∈ p.support,
    ((p.coeff d : ℚ) : ℝ) * (Real.exp t ^ d 0 * (Real.log 2 / t) ^ d 1) from
      funext (evaluation_sum p)]
  apply Finset.analyticAt_fun_sum
  intro d _
  exact analyticAt_const.mul ((analyticAt_rexp.fun_pow _).mul (hdiv.fun_pow _))

private def normalizedTerm (p : Poly) (m d : Exponents) (t : ℝ) : ℝ :=
  ((p.coeff d : ℚ) : ℝ) * Real.log 2 ^ d 1 *
    (t ^ ((m 1 : ℝ) - d 1) * Real.exp (((d 0 : ℝ) - m 0) * t))

private theorem evaluation_normalized (p : Poly) (m : Exponents) {t : ℝ} (ht : 0 < t) :
    (t ^ m 1 * Real.exp (-(m 0 : ℝ) * t)) * evaluation p t =
      ∑ d ∈ p.support, normalizedTerm p m d t := by
  rw [evaluation_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  calc
    _ = ((p.coeff d : ℚ) : ℝ) * Real.log 2 ^ d 1 *
        ((t ^ m 1 / t ^ d 1) * (Real.exp (-(m 0 : ℝ) * t) * Real.exp ((d 0 : ℝ) * t))) := by
          rw [div_pow, ← Real.exp_nat_mul t (d 0)]
          ring
    _ = _ := by
      unfold normalizedTerm
      rw [← Real.rpow_natCast t (m 1), ← Real.rpow_natCast t (d 1),
        ← Real.rpow_sub ht, ← Real.exp_add]
      congr 3
      ring

private theorem normalizedTerm_limit {p : Poly} {m d : Exponents}
    (h : d 0 < m 0 ∨ d 0 = m 0 ∧ m 1 < d 1) :
    Tendsto (normalizedTerm p m d) atTop (𝓝 0) := by
  let c : ℝ := ((p.coeff d : ℚ) : ℝ) * Real.log 2 ^ d 1
  change Tendsto (fun t : ℝ => c *
    (t ^ ((m 1 : ℝ) - d 1) * Real.exp (((d 0 : ℝ) - m 0) * t))) atTop (𝓝 0)
  rcases h with h | ⟨he, h⟩
  · have hp : 0 < (m 0 : ℝ) - (d 0 : ℝ) := sub_pos.mpr (by exact_mod_cast h)
    have he : (d 0 : ℝ) - m 0 = -((m 0 : ℝ) - d 0) := by ring
    rw [he]
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        ((m 1 : ℝ) - d 1) ((m 0 : ℝ) - d 0) hp).const_mul c
  · have hp : 0 < (d 1 : ℝ) - (m 1 : ℝ) := sub_pos.mpr (by exact_mod_cast h)
    simp only [he, sub_self, zero_mul, Real.exp_zero, mul_one]
    rw [show (m 1 : ℝ) - d 1 = -((d 1 : ℝ) - m 1) by ring]
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hp).const_mul c

-- The term with the largest exponential degree and then the smallest inverse-power degree survives.
private theorem evaluation_not_zero {p : Poly} (hp : p ≠ 0) :
    ¬ EqOn (evaluation p) 0 (Ioi 0) := by
  classical
  have hne : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h =>
    hp (support_eq_empty.mp h)
  obtain ⟨m₀, hm₀, hmax⟩ := p.support.exists_max_image (fun d => d 0) hne
  let candidates := p.support.filter fun d => d 0 = m₀ 0
  have hm₀' : m₀ ∈ candidates := Finset.mem_filter.mpr ⟨hm₀, rfl⟩
  obtain ⟨m, hm, hmin⟩ := candidates.exists_min_image (fun d => d 1) ⟨m₀, hm₀'⟩
  obtain ⟨hm', hm0⟩ := Finset.mem_filter.mp hm
  let c : ℝ := ((p.coeff m : ℚ) : ℝ) * Real.log 2 ^ m 1
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast (mem_support_iff.mp hm'))
    (pow_ne_zero _ (ne_of_gt (Real.log_pos (by norm_num))))
  have hterm (d : Exponents) (hd : d ∈ p.support) :
      Tendsto (normalizedTerm p m d) atTop (𝓝 (if d = m then c else 0)) := by
    by_cases he : d = m
    · subst d
      rw [if_pos rfl]
      change Tendsto (fun t : ℝ => c *
        (t ^ ((m 1 : ℝ) - m 1) * Real.exp (((m 0 : ℝ) - m 0) * t))) atTop (𝓝 c)
      simpa only [sub_self, Real.rpow_zero, zero_mul, Real.exp_zero, mul_one] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => c) atTop (𝓝 c))
    · rw [if_neg he]
      apply normalizedTerm_limit
      have hd₀ : d 0 ≤ m 0 := by rw [hm0]; exact hmax d hd
      rcases hd₀.lt_or_eq with hn | hn
      · exact Or.inl hn
      right
      refine ⟨hn, lt_of_le_of_ne (hmin d (Finset.mem_filter.mpr ⟨hd, hn.trans hm0⟩)) ?_⟩
      intro hn'
      apply he
      ext i
      fin_cases i
      · exact hn
      · exact hn'.symm
  have hlim : Tendsto (fun t => ∑ d ∈ p.support, normalizedTerm p m d t) atTop (𝓝 c) := by
    simpa [hm'] using tendsto_finsetSum p.support hterm
  intro hzero
  have hEq : (fun t => ∑ d ∈ p.support, normalizedTerm p m d t) =ᶠ[atTop]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← evaluation_normalized p m ht, hzero ht]
    simp
  exact hc (tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds hEq)

private theorem countable_polynomials : Countable Poly := by
  classical
  let graph : Poly → Finset (ℕ × ℕ × ℚ) :=
    fun p => p.support.image fun d => (d 0, d 1, p.coeff d)
  suffices hi : Function.Injective graph from hi.countable
  have compare {p q : Poly} {d : Exponents} (h : graph p = graph q)
      (hd : p.coeff d ≠ 0) : p.coeff d = q.coeff d := by
    have hm : (d 0, d 1, p.coeff d) ∈ graph q := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨d, mem_support_iff.mpr hd, rfl⟩
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp hm
    have heq : e = d := by
      ext i
      fin_cases i
      · exact congrArg Prod.fst he
      · exact congrArg (fun p : ℕ × ℕ × ℚ => p.2.1) he
    subst e
    exact (congrArg (fun p : ℕ × ℕ × ℚ => p.2.2) he).symm
  intro p q h
  ext d
  by_cases hp : p.coeff d = 0
  · by_cases hq : q.coeff d = 0
    · rw [hp, hq]
    · exact (compare h.symm hq).symm
  · exact compare h hp

private theorem countable_roots {p : Poly} (hp : p ≠ 0) :
    ({t | evaluation p t = 0} ∩ Ioi 0).Countable := by
  have hd := (evaluation_analytic p).eqOn_zero_or_eventually_ne_zero_of_preconnected
    ((convex_Ioi (0 : ℝ)).isPreconnected)
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply isDiscrete_of_codiscreteWithin
  change ∀ᶠ t in codiscreteWithin (Ioi 0), evaluation p t ≠ 0
  exact hd.resolve_left (evaluation_not_zero hp)

private theorem exists_independent : ∃ t : ℝ, 0 < t ∧ AlgebraicIndependent ℚ (curve t) := by
  letI : Countable Poly := countable_polynomials
  let bad : Set ℝ := ⋃ p : {p : Poly // p ≠ 0}, {t | evaluation p.1 t = 0} ∩ Ioi 0
  have hbad : bad.Countable := Set.countable_iUnion fun p => countable_roots p.2
  have hn : ¬ Ioo (0 : ℝ) 1 ⊆ bad := fun h =>
    (not_le_of_gt zero_lt_one) (Cardinal.Real.Ioo_countable_iff.mp (hbad.mono h))
  obtain ⟨t, ht, ht'⟩ := Set.not_subset.mp hn
  refine ⟨t, ht.1, algebraicIndependent_iff.mpr fun p hp => ?_⟩
  by_contra hp'
  exact ht' (mem_iUnion.mpr ⟨⟨p, hp'⟩, hp, ht.1⟩)

end

end OMA.P_mo_472302

open OMA.P_mo_472302 in
theorem OMA.solution : type_of% @OMA.S_mo_472302.main := by
  obtain ⟨t, ht, hind⟩ := exists_independent
  refine ⟨Real.exp t, Real.log 2 / t, Real.exp_pos t, ?_, ?_, hind, 2, ?_⟩
  · exact (hind.transcendental 0).irrational
  · exact (hind.transcendental 1).irrational
  rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp,
    show t * (Real.log 2 / t) = Real.log 2 by field_simp [ht.ne']]
  simpa using Real.exp_log (show 0 < (2 : ℝ) by norm_num)
