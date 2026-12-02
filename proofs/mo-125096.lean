import OMAStatements.S_mo_125096
import Mathlib

namespace OMA.P_mo_125096

private noncomputable def block {n : ℕ} (a b : ℝ) (v : Fin (n + 2) → ℝ) :
    Fin (n + 2) → ℝ :=
  Fin.cons (a * v 0 + b * v (Fin.succ 0))
    (Fin.cons (b * v 0 + a * v (Fin.succ 0)) (fun i : Fin n => v i.succ.succ))

private theorem block_comp {n : ℕ} (a b c e : ℝ) (v : Fin (n + 2) → ℝ) :
    block a b (block c e v) = block (a * c + b * e) (a * e + b * c) v := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
  all_goals simp [block] <;> ring

private theorem block_id {n : ℕ} (v : Fin (n + 2) → ℝ) : block 1 0 v = v := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
  all_goals simp [block]

private noncomputable def coordinates (n : ℕ) :
    (Fin (n + 2) → ℝ) ≃ₗ[ℝ] (Fin (n + 2) → ℝ) where
  toFun := block (9 / 8) (-3 / 8)
  invFun := block 1 (1 / 3)
  left_inv v := by
    rw [block_comp]
    norm_num [block_id]
  right_inv v := by
    rw [block_comp]
    norm_num [block_id]
  map_add' v w := by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    all_goals simp [block] <;> ring
  map_smul' r v := by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    all_goals simp [block, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem pair_bound {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |9 / 8 * x + (-3 / 8) * y| + |(-3 / 8) * x + 9 / 8 * y| ≤ 3 / 2 := by
  rcases le_total 0 (9 / 8 * x + (-3 / 8) * y) with ha | ha <;>
    rcases le_total 0 ((-3 / 8) * x + 9 / 8 * y) with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    linarith [hx.2, hy.2]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    linarith [hx.2, hy.1]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    linarith [hx.1, hy.2]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    linarith [hx.1, hy.1]

private theorem basis_in_cube {n : ℕ} (i j : Fin (n + 2)) :
    0 ≤ block 1 (1 / 3) (Pi.single i 1) j ∧ block 1 (1 / 3) (Pi.single i 1) j ≤ 1 := by
  let v : Fin (n + 2) → ℝ := Pi.single i 1
  have hv (k : Fin (n + 2)) : 0 ≤ v k ∧ v k ≤ 1 := by
    by_cases hk : k = i <;> simp [v, Pi.single_apply, hk]
  have hs : v 0 + v (Fin.succ 0) ≤ 1 := by
    by_cases hi : (0 : Fin (n + 2)) = i
    · subst i
      simp [v, Pi.single_apply]
    · have h0 : v 0 = 0 := by simp [v, Pi.single_apply, hi]
      rw [h0, zero_add]
      exact (hv _).2
  change 0 ≤ block 1 (1 / 3) v j ∧ block 1 (1 / 3) v j ≤ 1
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j
  · simp only [block, Fin.cons_zero, one_mul]
    constructor <;> linarith [(hv 0).1, (hv (Fin.succ 0)).1]
  · simp only [block, Fin.cons_succ, Fin.cons_zero, one_mul]
    constructor <;> linarith [(hv 0).1, (hv (Fin.succ 0)).1]
  · simpa only [block, Fin.cons_succ] using hv k.succ.succ

end OMA.P_mo_125096

open OMA.P_mo_125096

theorem OMA.solution : type_of% @OMA.S_mo_125096.main := by
  intro d hd
  constructor
  · intro h
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 2 := ⟨d - 2, by omega⟩
    refine ⟨Module.Basis.ofEquivFun (coordinates n), (n : ℝ) + 3 / 2, ?_, ?_, ?_⟩
    · push_cast
      linarith
    · intro i j
      simp only [Module.Basis.coe_ofEquivFun]
      exact basis_in_cube i j
    · intro v hv
      simp only [Module.Basis.ofEquivFun_repr_apply]
      change (∑ i : Fin (n + 2), |block (9 / 8) (-3 / 8) v i|) ≤ (n : ℝ) + 3 / 2
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [block, Fin.cons_zero, Fin.cons_succ]
      have htail : (∑ i : Fin n, |v i.succ.succ|) ≤ (n : ℝ) := by
        calc
          _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [abs_of_nonneg (hv i.succ.succ).1]
            exact (hv i.succ.succ).2
          _ = _ := by simp
      linarith [pair_bound (hv 0) (hv (Fin.succ 0))]
  · rintro ⟨b, w, hw, hb, hbound⟩
    by_contra! hn
    have he : d = 1 := by omega
    subst d
    let v : Fin 1 → ℝ := fun _ => 1
    have hv := hbound v (by intro j; simp [v])
    have hc : b.repr v 0 * b 0 0 = 1 := by
      have hsum := congrFun (b.sum_repr v) (0 : Fin 1)
      simpa [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, v] using hsum
    have ha : |b.repr v 0| < 1 := by
      have hs : |b.repr v 0| ≤ w := by simpa [Fin.sum_univ_one] using hv
      exact hs.trans_lt (by simpa using hw)
    have h0 := hb 0 0
    have hlt : (1 : ℝ) < 1 := calc
      1 = |b.repr v 0| * b 0 0 := by
        rw [← abs_of_nonneg h0.1, ← abs_mul, hc, abs_one]
      _ ≤ |b.repr v 0| := mul_le_of_le_one_right (abs_nonneg _) h0.2
      _ < 1 := ha
    exact (lt_irrefl 1) hlt
