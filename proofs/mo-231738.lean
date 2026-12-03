import OMAStatements.S_mo_231738
import Mathlib

namespace OMA.P_mo_231738

open OMA.S_mo_231738
open Matrix Filter
open scoped Matrix Topology

private def vectors : Fin 4 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

private theorem vectors_injective : Function.Injective vectors := by
  intro a b hab
  have hcoords := And.intro (congrFun hab (0 : Fin 2)) (congrFun hab (1 : Fin 2))
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num [vectors] at hcoords

private theorem vectors_ne_zero (a : Fin 4) : vectors a ≠ 0 := by
  intro h
  have hcoords := And.intro (congrFun h (0 : Fin 2)) (congrFun h (1 : Fin 2))
  fin_cases a <;> norm_num [vectors] at hcoords

private theorem vectors_span : Submodule.span ℝ (Set.range vectors) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  have h₀ : vectors 0 ∈ Submodule.span ℝ (Set.range vectors) :=
    Submodule.subset_span (Set.mem_range_self 0)
  have h₁ : vectors 1 ∈ Submodule.span ℝ (Set.range vectors) :=
    Submodule.subset_span (Set.mem_range_self 1)
  have hx : x = x 0 • vectors 0 + x 1 • vectors 1 := by
    ext i
    fin_cases i <;> simp [vectors]
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h₀) (Submodule.smul_mem _ _ h₁)

private theorem vectors_not_orthogonal :
    ¬ Pairwise (fun a b => vectors a ⬝ᵥ vectors b = 0) := by
  intro h
  have h02 := h (i := (0 : Fin 4)) (j := (2 : Fin 4)) (by decide)
  norm_num [vectors, dotProduct, Fin.sum_univ_two, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail] at h02

-- The coordinate axes contribute I, as do the two diagonal directions.
private theorem step_fixed : step vectors (initial 2) = initial 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [step, vectors, initial, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

private theorem initial_not_idempotent : initial 2 * initial 2 ≠ initial 2 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [initial, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00

end OMA.P_mo_231738

open OMA.S_mo_231738 OMA.P_mo_231738 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_231738.main := by
  intro h
  obtain ⟨L, _, hL, _, hlim⟩ :=
    h 2 4 (by decide) (by decide) vectors vectors_injective vectors_ne_zero
      vectors_span vectors_not_orthogonal
  have hiter (k : ℕ) : (step vectors)^[k] (initial 2) = initial 2 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, step_fixed, ih]
  have hconst : Tendsto (fun k : ℕ => (step vectors)^[k] (initial 2)) atTop (𝓝 (initial 2)) := by
    simpa only [hiter] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => initial 2) atTop (𝓝 (initial 2)))
  have heq : L = initial 2 := tendsto_nhds_unique hlim hconst
  exact initial_not_idempotent (heq ▸ hL)
