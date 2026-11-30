import OMAStatements.S_mo_104141
import Mathlib

open Filter Topology OMA.S_mo_104141

namespace OMA.P_mo_104141

theorem comp_mem (g : ℝ → ℝ) (hg : Continuous g) (f : Ba1) :
    IsBaireOne (fun x => g (f.1 x)) := by
  have hf : IsBaireOne f.1 := f.2
  obtain ⟨F, hF, hFf⟩ := hf
  exact ⟨fun n x => g (F n x), fun n => hg.comp (hF n),
    fun x => (hg.tendsto _).comp (hFf x)⟩

theorem isUnit_of_ge (f : Ba1) (hf : ∀ x, (1 / 2 : ℝ) ≤ f.1 x) : IsUnit f := by
  have hg : Continuous (fun t : ℝ => (max t (1 / 2))⁻¹) := by
    refine (continuous_id.max continuous_const).inv₀ (fun t => ?_)
    exact (lt_of_lt_of_le (by norm_num) (le_max_right t (1 / 2))).ne'
  let g : Ba1 := ⟨fun x => (max (f.1 x) (1 / 2))⁻¹, comp_mem _ hg f⟩
  have hfg : f * g = 1 := by
    apply Subtype.ext
    funext x
    show f.1 x * (max (f.1 x) (1 / 2))⁻¹ = 1
    rw [max_eq_left (hf x)]
    have : f.1 x ≠ 0 := by linarith [hf x]
    field_simp
  exact ⟨Units.mkOfMulEqOne f g hfg, rfl⟩

theorem delta_mem (x : I01) : IsBaireOne (fun y : I01 => if y = x then (1 : ℝ) else 0) := by
  refine ⟨fun n y => max 0 (1 - ((n : ℝ) + 1) * dist y x), fun n => ?_, fun y => ?_⟩
  · exact continuous_const.max
      (continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const)))
  · by_cases h : y = x
    · subst h
      simp
    · simp only [h, if_false]
      have hd : 0 < dist y x := dist_pos.mpr h
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [eventually_ge_atTop ⌈1 / dist y x⌉₊] with n hn
      have h1 : 1 / dist y x ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
      have h2 : 1 ≤ (n : ℝ) * dist y x := by
        rw [div_le_iff₀ hd] at h1
        linarith
      have h3 : 1 ≤ ((n : ℝ) + 1) * dist y x := by nlinarith
      rw [max_eq_left (by linarith)]

def J : Ideal Ba1 where
  carrier := {f | Set.Finite {x | f.1 x ≠ 0}}
  add_mem' := by
    intro a b ha hb
    refine (Set.Finite.union ha hb).subset ?_
    intro x hx
    have e : (a + b).1 x = a.1 x + b.1 x := rfl
    simp only [Set.mem_setOf_eq, Set.mem_union] at hx ⊢
    by_contra hc
    push_neg at hc
    apply hx
    rw [e, hc.1, hc.2]
    simp
  zero_mem' := by
    show Set.Finite {x | (0 : Ba1).1 x ≠ 0}
    convert Set.finite_empty (α := I01)
    ext x
    simp
  smul_mem' := by
    intro c f hf
    refine Set.Finite.subset hf ?_
    intro x hx
    have e : (c • f).1 x = c.1 x * f.1 x := rfl
    simp only [Set.mem_setOf_eq] at hx ⊢
    intro hc
    apply hx
    rw [e, hc]
    simp

theorem J_ne_top : J ≠ ⊤ := by
  intro h
  have h1 : (1 : Ba1) ∈ J := h ▸ Submodule.mem_top
  have h2 : Set.Finite {x : I01 | (1 : Ba1).1 x ≠ 0} := h1
  have h3 : {x : I01 | (1 : Ba1).1 x ≠ 0} = Set.univ := by
    ext x
    simp
  rw [h3, Set.finite_univ_iff] at h2
  have hinf : Infinite I01 := (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).to_subtype
  exact not_finite I01

end OMA.P_mo_104141

open OMA.P_mo_104141 in
theorem OMA.solution : type_of% @OMA.S_mo_104141.main := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J J_ne_top
    refine ⟨M, hM, fun x heq => ?_⟩
    let δ : Ba1 := ⟨fun y : I01 => if y = x then (1 : ℝ) else 0, delta_mem x⟩
    have hδJ : δ ∈ J := by
      show Set.Finite {y : I01 | δ.1 y ≠ 0}
      refine (Set.finite_singleton x).subset ?_
      intro y hy
      by_contra hne
      apply hy
      show (if y = x then (1 : ℝ) else 0) = 0
      rw [if_neg (Set.mem_singleton_iff.not.mp hne)]
    have hδM : δ ∈ M := hJM hδJ
    rw [heq, M1, RingHom.mem_ker] at hδM
    change (if x = x then (1 : ℝ) else 0) = 0 at hδM
    simp at hδM
  · intro P hP
    obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
    refine ⟨M, ⟨hM, hPM⟩, ?_⟩
    rintro N ⟨hN, hPN⟩
    by_contra hNM
    have hsup : N ⊔ M = ⊤ := hN.coprime_of_ne hM hNM
    have h1 : (1 : Ba1) ∈ N ⊔ M := hsup ▸ Submodule.mem_top
    obtain ⟨n, hn, m, hm, hnm⟩ := Submodule.mem_sup.mp h1
    have hnm' : ∀ x, n.1 x + m.1 x = 1 := fun x => by
      have := congrArg (fun f : Ba1 => f.1 x) hnm
      simpa using this
    let a : Ba1 := ⟨fun x => max (1 / 2 - m.1 x) 0,
      comp_mem (fun t => max (1 / 2 - t) 0) (by fun_prop) m⟩
    let b : Ba1 := ⟨fun x => max (m.1 x - 1 / 2) 0,
      comp_mem (fun t => max (t - 1 / 2) 0) (by fun_prop) m⟩
    have hab : a * b = 0 := by
      apply Subtype.ext
      funext x
      show max (1 / 2 - m.1 x) 0 * max (m.1 x - 1 / 2) 0 = 0
      rcases le_total (m.1 x) (1 / 2) with h | h
      · rw [max_eq_right (by linarith : m.1 x - 1 / 2 ≤ 0)]
        ring
      · rw [max_eq_right (by linarith : 1 / 2 - m.1 x ≤ 0)]
        ring
    have habP : a * b ∈ P := by
      rw [hab]
      exact P.zero_mem
    rcases hP.mem_or_mem habP with ha | hb
    · have hu : IsUnit (a + m) := isUnit_of_ge _ (fun x => by
        show 1 / 2 ≤ max (1 / 2 - m.1 x) 0 + m.1 x
        rcases le_total (m.1 x) (1 / 2) with h | h
        · rw [max_eq_left (by linarith)]
          linarith
        · rw [max_eq_right (by linarith)]
          linarith)
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ (M.add_mem (hPM ha) hm) hu)
    · have hu : IsUnit (b + n) := isUnit_of_ge _ (fun x => by
        show 1 / 2 ≤ max (m.1 x - 1 / 2) 0 + n.1 x
        have hx := hnm' x
        rcases le_total (m.1 x) (1 / 2) with h | h
        · rw [max_eq_right (by linarith)]
          linarith
        · rw [max_eq_left (by linarith)]
          linarith)
      exact hN.ne_top (Ideal.eq_top_of_isUnit_mem _ (N.add_mem (hPN hb) hn) hu)
