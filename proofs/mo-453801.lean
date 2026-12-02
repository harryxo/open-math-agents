import OMAStatements.S_mo_453801
import Mathlib

namespace OMA.P_mo_453801

open OMA.S_mo_453801

private theorem shift_marginals (f : Table) (t : ℝ) (p q r : PairTable) :
    HasMarginals (shift f t) p q r ↔ HasMarginals f p q r := by
  have xy (x y : Bool) :
      shift f t x y false + shift f t x y true = f x y false + f x y true := by
    cases x <;> cases y <;> simp [shift] <;> ring
  have xz (x z : Bool) :
      shift f t x false z + shift f t x true z = f x false z + f x true z := by
    cases x <;> cases z <;> simp [shift] <;> ring
  have yz (y z : Bool) :
      shift f t false y z + shift f t true y z = f false y z + f true y z := by
    cases y <;> cases z <;> simp [shift] <;> ring
  simp only [HasMarginals, xy, xz, yz]

private theorem shift_from_marginals {g : Table} {p q r : PairTable}
    (h : HasMarginals g p q r) :
    shift (signed p q r) (g false false false) = g := by
  rcases h with ⟨xy, xz, yz⟩
  have p00 := xy false false
  have p01 := xy false true
  have p10 := xy true false
  have p11 := xy true true
  have q00 := xz false false
  have q10 := xz true false
  have r00 := yz false false
  funext x y z
  cases x <;> cases y <;> cases z <;> simp [signed, shift] <;> linarith

private theorem nonneg_iff (f : Table) (t : ℝ) :
    (∀ x y z, 0 ≤ shift f t x y z) ↔ t ∈ Set.Icc (lower f) (upper f) := by
  have move_neg (x : ℝ) : -t ≤ x ↔ -x ≤ t := by
    constructor <;> intro h <;> linarith
  simp [Bool.forall_bool, shift, Set.mem_Icc, lower, upper, ← neg_le_iff_add_nonneg]
  simp only [move_neg]
  tauto

private theorem joint_of_nonneg {f : Table} {p q r : PairTable}
    (hp : IsPairLaw p) (hm : HasMarginals f p q r) (hn : ∀ x y z, 0 ≤ f x y z) :
    IsJointLaw f := by
  refine ⟨hn, ?_⟩
  rw [hm.1 false false, hm.1 false true, hm.1 true false, hm.1 true true]
  exact hp.2

private theorem even_lower_zero (f : Table) : evenProduct (shift f (lower f)) = 0 := by
  simp [evenProduct, shift, lower, max_def]
  split_ifs <;> simp

private theorem odd_upper_zero (f : Table) : oddProduct (shift f (upper f)) = 0 := by
  simp [oddProduct, shift, upper, min_def]
  split_ifs <;> simp

private theorem even_pos (f : Table) {t : ℝ} (h : lower f < t) :
    0 < evenProduct (shift f t) := by
  rcases (show (-f false false false < t ∧ -f false true true < t) ∧
      (-f true false true < t ∧ -f true true false < t) by
    simpa only [lower, max_lt_iff] using h) with ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩
  simp [evenProduct, shift]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

private theorem odd_pos (f : Table) {t : ℝ} (h : t < upper f) :
    0 < oddProduct (shift f t) := by
  rcases (show (t < f false false true ∧ t < f false true false) ∧
      (t < f true false false ∧ t < f true true true) by
    simpa only [upper, lt_min_iff] using h) with ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩
  simp [oddProduct, shift]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

private theorem balanced_exists (f : Table) (h : lower f ≤ upper f) :
    ∃ t ∈ Set.Icc (lower f) (upper f), evenProduct (shift f t) = oddProduct (shift f t) := by
  rcases eq_or_lt_of_le h with he | hl
  · refine ⟨lower f, ⟨le_rfl, h⟩, ?_⟩
    rw [even_lower_zero, he, odd_upper_zero]
  let balance (t : ℝ) : ℝ := evenProduct (shift f t) - oddProduct (shift f t)
  have continuous_balance : Continuous balance := by
    simp [balance, evenProduct, oddProduct, shift]
    fun_prop
  have low : balance (lower f) ≤ 0 := by
    dsimp [balance]
    rw [even_lower_zero]
    linarith [odd_pos f hl]
  have high : 0 ≤ balance (upper f) := by
    dsimp [balance]
    rw [odd_upper_zero]
    linarith [even_pos f hl]
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc h continuous_balance.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (balance (lower f)) (balance (upper f)) from ⟨low, high⟩)
  exact ⟨t, ht, sub_eq_zero.mp hz⟩

private theorem balanced_interior (f : Table) {t : ℝ}
    (h : lower f < upper f) (ht : t ∈ Set.Icc (lower f) (upper f))
    (hb : evenProduct (shift f t) = oddProduct (shift f t)) :
    t ∈ Set.Ioo (lower f) (upper f) := by
  refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
  · intro e
    subst t
    rw [even_lower_zero] at hb
    linarith [odd_pos f h]
  · intro e
    subst t
    rw [odd_upper_zero] at hb
    linarith [even_pos f h]

private theorem pos_of_interior (f : Table) {t : ℝ}
    (ht : t ∈ Set.Ioo (lower f) (upper f)) (x y z : Bool) : 0 < shift f t x y z := by
  have h : lower f ≤ upper f := ht.1.le.trans ht.2.le
  have lo := (nonneg_iff f _).2 ⟨le_rfl, h⟩ x y z
  have hi := (nonneg_iff f _).2 ⟨h, le_rfl⟩ x y z
  cases parity : xor (xor x y) z <;> simp [shift, parity] at lo hi ⊢ <;>
    linarith only [lo, hi, ht.1, ht.2]

private theorem entropy_tangent_lt {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≠ x) :
    Real.negMulLog y < Real.negMulLog x + (-Real.log x - 1) * (y - x) := by
  let z := y / x
  have hz : z * x = y := div_mul_cancel₀ _ hx.ne'
  have hzn : z ≠ 1 := by
    intro he
    rw [he, one_mul] at hz
    exact hyx hz.symm
  have bound := mul_lt_mul_of_pos_left
    (Real.negMulLog_lt_one_sub_self (div_nonneg hy hx.le) hzn) hx
  calc
    Real.negMulLog y = x * Real.negMulLog z + z * Real.negMulLog x := by
      rw [← Real.negMulLog_mul, hz]
    _ < x * (1 - z) + z * Real.negMulLog x := add_lt_add_left bound _
    _ = Real.negMulLog x + (-Real.log x - 1) * (y - x) := by
      unfold Real.negMulLog
      linear_combination -(Real.log x + 1) * hz

private theorem log_product (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Real.log (a * b * c * d) = Real.log a + Real.log b + Real.log c + Real.log d := by
  rw [Real.log_mul (mul_pos (mul_pos ha hb) hc).ne' hd.ne',
    Real.log_mul (mul_pos ha hb).ne' hc.ne', Real.log_mul ha.ne' hb.ne']

private theorem entropy_lt_of_balanced (f : Table) {s t : ℝ}
    (hs : s ∈ Set.Icc (lower f) (upper f)) (ht : t ∈ Set.Icc (lower f) (upper f))
    (hb : evenProduct (shift f t) = oddProduct (shift f t)) (hst : s ≠ t) :
    entropy (shift f s) < entropy (shift f t) := by
  have hl : lower f < upper f := by
    by_contra! h
    exact hst (by linarith only [hs.1, hs.2, ht.1, ht.2, h])
  let g := shift f t
  let k := shift f s
  have gp := pos_of_interior f (balanced_interior f hl ht hb)
  have kn := (nonneg_iff f s).2 hs
  have delta (x y z : Bool) :
      k x y z - g x y z = if xor (xor x y) z then -(s - t) else s - t := by
    cases h : xor (xor x y) z <;> simp [g, k, shift, h] <;> ring
  have different (x y z : Bool) : k x y z ≠ g x y z := by
    intro he
    have h := delta x y z
    rw [he, sub_self] at h
    cases parity : xor (xor x y) z <;> simp [parity] at h <;>
      exact hst (by linarith only [h])
  have tangent (x y z : Bool) : Real.negMulLog (k x y z) <
      Real.negMulLog (g x y z) + (-Real.log (g x y z) - 1) * (k x y z - g x y z) :=
    entropy_tangent_lt (gp x y z) (kn x y z) (different x y z)
  change evenProduct g = oddProduct g at hb
  unfold evenProduct oddProduct at hb
  have logs := congrArg Real.log hb
  rw [log_product _ _ _ _ (gp false false false) (gp false true true)
      (gp true false true) (gp true true false),
    log_product _ _ _ _ (gp false false true) (gp false true false)
      (gp true false false) (gp true true true)] at logs
  have cancel :
      (-Real.log (g false false false) - 1) * (k false false false - g false false false) +
      (-Real.log (g false true true) - 1) * (k false true true - g false true true) +
      (-Real.log (g true false true) - 1) * (k true false true - g true false true) +
      (-Real.log (g true true false) - 1) * (k true true false - g true true false) +
      (-Real.log (g false false true) - 1) * (k false false true - g false false true) +
      (-Real.log (g false true false) - 1) * (k false true false - g false true false) +
      (-Real.log (g true false false) - 1) * (k true false false - g true false false) +
      (-Real.log (g true true true) - 1) * (k true true true - g true true true) = 0 := by
    simp [delta]
    linear_combination -(s - t) * logs
  change entropy k < entropy g
  unfold entropy
  linarith only [cancel, tangent false false false, tangent false true true,
    tangent true false true, tangent true true false, tangent false false true,
    tangent false true false, tangent true false false, tangent true true true]

end OMA.P_mo_453801

open OMA.S_mo_453801 OMA.P_mo_453801

theorem OMA.solution : type_of% @OMA.S_mo_453801.main := by
  intro p q r hp _ _
  let f := signed p q r
  change ((∃ g : Table, IsJointLaw g ∧ HasMarginals g p q r) ↔
      HasMarginals f p q r ∧ lower f ≤ upper f) ∧ _
  constructor
  · constructor
    · rintro ⟨g, hgn, hgm⟩
      let s := g false false false
      have hg : shift f s = g := shift_from_marginals hgm
      have hs : s ∈ Set.Icc (lower f) (upper f) :=
        (nonneg_iff f s).1 (hg.symm ▸ hgn.1)
      exact ⟨(shift_marginals f s p q r).1 (hg.symm ▸ hgm), hs.1.trans hs.2⟩
    · rintro ⟨hm, hle⟩
      have hsm := (shift_marginals f (lower f) p q r).2 hm
      have hsn := (nonneg_iff f (lower f)).2 ⟨le_rfl, hle⟩
      exact ⟨shift f (lower f), joint_of_nonneg hp hsm hsn, hsm⟩
  · intro hm hle
    obtain ⟨t, ht, hb⟩ := balanced_exists f hle
    have htm := (shift_marginals f t p q r).2 hm
    refine ⟨t, ht, hb, ?_, joint_of_nonneg hp htm ((nonneg_iff f t).2 ht), htm, ?_⟩
    · intro s hs hsb
      by_contra hst
      exact (entropy_lt_of_balanced f hs ht hb hst).asymm
        (entropy_lt_of_balanced f ht hs hsb (Ne.symm hst))
    · intro g hgn hgm hne
      let s := g false false false
      have hg : shift f s = g := shift_from_marginals hgm
      have hs : s ∈ Set.Icc (lower f) (upper f) :=
        (nonneg_iff f s).1 (hg.symm ▸ hgn.1)
      have hst : s ≠ t := by
        intro e
        exact hne (hg.symm.trans (congrArg (shift f) e))
      rw [← hg]
      exact entropy_lt_of_balanced f hs ht hb hst
