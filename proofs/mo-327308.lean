import OMAStatements.S_mo_327308
import Mathlib

namespace OMA.P_mo_327308

open Filter Topology

noncomputable def a (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

noncomputable def xs (n : ℕ) : ℝ := - a n

noncomputable def ys (n : ℕ) : ℝ := - a n + a n ^ (n + 2)

lemma a_pos (n : ℕ) : 0 < a n := by unfold a; positivity

lemma a_le_half (n : ℕ) : a n ≤ 1 / 2 := by
  unfold a
  calc (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 2 := by norm_num

lemma a_le_one (n : ℕ) : a n ≤ 1 := (a_le_half n).trans (by norm_num)

lemma a_succ (n : ℕ) : a (n + 1) = a n / 2 := by unfold a; rw [pow_succ]; ring

lemma tendsto_a : Tendsto a atTop (𝓝 0) := by
  have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  exact this.comp (tendsto_add_atTop_nat 1)

lemma pow_le_a (n k : ℕ) (hk : 1 ≤ k) : a n ^ k ≤ a n := by
  calc a n ^ k ≤ a n ^ 1 := pow_le_pow_of_le_one (a_pos n).le (a_le_one n) hk
    _ = a n := pow_one _

lemma xs_le (n : ℕ) : xs n ≤ 0 := by unfold xs; linarith [a_pos n]

lemma ys_le (n : ℕ) : ys n ≤ 0 := by unfold ys; linarith [pow_le_a n (n + 2) (by omega)]

lemma xs_le_ys (n : ℕ) : xs n ≤ ys n := by
  unfold xs ys; have := pow_pos (a_pos n) (n + 2); linarith

lemma neg_one_le_xs (n : ℕ) : -1 ≤ xs n := by unfold xs; linarith [a_le_one n]

lemma exists_gt (w : ℝ) (hw : w < 0) : ∃ k, w < xs k := by
  have h : ∀ᶠ n in atTop, a n < -w := tendsto_a.eventually (gt_mem_nhds (by linarith))
  obtain ⟨k, hk⟩ := h.exists
  exact ⟨k, by unfold xs; linarith⟩

lemma sup_xs : (⨆ k, xs k) = 0 :=
  ciSup_eq_of_forall_le_of_forall_lt_exists_gt xs_le (fun w hw => exists_gt w hw)

lemma sup_ys : (⨆ k, ys k) = 0 :=
  ciSup_eq_of_forall_le_of_forall_lt_exists_gt ys_le (fun w hw => by
    obtain ⟨k, hk⟩ := exists_gt w hw
    exact ⟨k, lt_of_lt_of_le hk (xs_le_ys k)⟩)

lemma xs_strictMono : StrictMono xs := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold xs; rw [a_succ]; linarith [a_pos n]

lemma ys_strictMono : StrictMono ys := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold ys
  rw [a_succ]
  have h1 : a n ^ (n + 2) ≤ a n ^ 2 :=
    pow_le_pow_of_le_one (a_pos n).le (a_le_one n) (by omega)
  have h2 : a n ^ 2 ≤ a n / 2 := by
    have := a_le_half n; have := a_pos n; nlinarith
  have h3 : 0 < (a n / 2) ^ (n + 1 + 2) := pow_pos (by linarith [a_pos n]) _
  linarith

lemma bdd_xs : Bornology.IsBounded (Set.range xs) := by
  refine (Metric.isBounded_Icc (-1 : ℝ) 0).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨neg_one_le_xs n, xs_le n⟩

lemma bdd_ys : Bornology.IsBounded (Set.range ys) := by
  refine (Metric.isBounded_Icc (-1 : ℝ) 0).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨(neg_one_le_xs n).trans (xs_le_ys n), ys_le n⟩

lemma ratio_eq (n : ℕ) : |xs n - 0| / |ys n - 0| = (1 - a n ^ (n + 1))⁻¹ := by
  rw [sub_zero, sub_zero, abs_of_nonpos (xs_le n), abs_of_nonpos (ys_le n)]
  unfold xs ys
  have ha := a_pos n
  have hy : -(-a n + a n ^ (n + 2)) = a n * (1 - a n ^ (n + 1)) := by ring
  rw [neg_neg, hy, div_mul_eq_div_div, div_self ha.ne', one_div]

lemma ratio_tendsto : Tendsto (fun n => |xs n - 0| / |ys n - 0|) atTop (𝓝 1) := by
  simp_rw [ratio_eq]
  have ht : Tendsto (fun n => a n ^ (n + 1)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (pow_pos (a_pos n) _).le) (fun n => pow_le_a n (n + 1) (by omega))
      tendsto_a
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).inv₀ (by norm_num)
  simpa using h1

lemma no_analytic (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (h : ∀ k, f (xs (φ k)) = ys (φ k)) : False := by
  set g : ℝ → ℝ := fun z => f z - z with hg
  have hga : AnalyticAt ℝ g 0 := hf.sub analyticAt_id
  have hval : ∀ k, g (xs (φ k)) = a (φ k) ^ (φ k + 2) := by
    intro k; simp only [hg, h k]; unfold xs ys; ring
  have hxt : Tendsto (fun k => xs (φ k)) atTop (𝓝 0) := by
    have hx : Tendsto xs atTop (𝓝 0) := by
      have h2 := tendsto_a.neg
      rw [neg_zero] at h2
      exact h2
    exact hx.comp hφ.tendsto_atTop
  have hnz : ¬ ∀ᶠ z in 𝓝 0, g z = 0 := by
    intro hev
    obtain ⟨k, hk⟩ := (hxt.eventually hev).exists
    rw [hval k] at hk
    exact (pow_pos (a_pos (φ k)) _).ne' hk
  obtain ⟨m, h0, h0a, h0ne, heq⟩ := (hga.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hnz
  have hev : ∀ᶠ k in atTop, g (xs (φ k)) = (xs (φ k) - 0) ^ m • h0 (xs (φ k)) :=
    hxt.eventually heq
  have hcont : Tendsto (fun k => h0 (xs (φ k))) atTop (𝓝 (h0 0)) :=
    (h0a.continuousAt.tendsto).comp hxt
  have hsmall : Tendsto (fun k => |h0 (xs (φ k))|) atTop (𝓝 0) := by
    have hle : ∀ᶠ k in atTop, |h0 (xs (φ k))| ≤ a (φ k) := by
      filter_upwards [hev, eventually_ge_atTop m] with k hk hkm
      have hm : m ≤ φ k := hkm.trans (hφ.id_le k)
      rw [hval k, sub_zero, smul_eq_mul] at hk
      have hxabs : |xs (φ k)| = a (φ k) := by
        unfold xs; rw [abs_neg, abs_of_pos (a_pos _)]
      have habs : a (φ k) ^ (φ k + 2) = a (φ k) ^ m * |h0 (xs (φ k))| := by
        have h' := congrArg abs hk
        rw [abs_mul, abs_pow, abs_pow, hxabs, abs_of_pos (a_pos _)] at h'
        exact h'
      have hsplit : a (φ k) ^ (φ k + 2) = a (φ k) ^ m * a (φ k) ^ (φ k + 2 - m) := by
        rw [← pow_add]; congr 1; omega
      have hpos : 0 < a (φ k) ^ m := pow_pos (a_pos _) _
      have hh : |h0 (xs (φ k))| = a (φ k) ^ (φ k + 2 - m) := by
        rw [hsplit] at habs
        exact (mul_left_cancel₀ hpos.ne' habs).symm
      rw [hh]
      exact pow_le_a _ _ (by omega)
    exact squeeze_zero' (Eventually.of_forall fun k => abs_nonneg _) hle
      (tendsto_a.comp hφ.tendsto_atTop)
  have habs0 : |h0 0| = 0 := tendsto_nhds_unique hcont.abs hsmall
  exact h0ne (abs_eq_zero.mp habs0)

end OMA.P_mo_327308

open OMA.P_mo_327308 in
theorem OMA.solution : type_of% @OMA.S_mo_327308.main := by
  refine ⟨xs, ys, xs_strictMono, ys_strictMono, bdd_xs, bdd_ys, ⟨1, one_pos, ?_⟩, ?_⟩
  · rw [sup_xs, sup_ys]
    exact ratio_tendsto
  · rintro ⟨f, hf, φ, hφ, h⟩
    rw [sup_xs] at hf
    exact no_analytic f hf φ hφ h
