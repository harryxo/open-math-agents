import OMAStatements.S_mo_234864
import Mathlib

open scoped MatrixOrder ComplexOrder

namespace OMA.P_mo_234864

open Matrix

private theorem trace_cfc_diagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (f : ℝ → ℝ) (h : (diagonal (fun i => (p i : ℂ))).IsHermitian) :
    (cfc f (diagonal (fun i => (p i : ℂ)))).trace = (↑(∑ i, f (p i)) : ℂ) := by
  have hroots :
      Finset.univ.val.map (fun i => (h.eigenvalues i : ℂ)) =
        Finset.univ.val.map (fun i => (p i : ℂ)) := by
    change Finset.univ.val.map (RCLike.ofReal ∘ h.eigenvalues) = _
    rw [← h.roots_charpoly_eq_eigenvalues, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hs := congrArg (fun s : Multiset ℂ => (s.map fun z => (f z.re : ℂ)).sum) hroots
  rw [h.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal, Complex.ofReal_sum]
  simpa only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_apply,
    Complex.ofReal_re] using! hs

end OMA.P_mo_234864

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_234864.main := by
  intro ι _ _ p hp hsum α _
  let ρ := diagonal (fun i => (p i : ℂ))
  have hρ : ρ.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ (p i : ℂ)
    exact_mod_cast hp i
  refine ⟨ρ, hρ, ?_, ?_⟩
  · rw [show ρ.trace = (↑(∑ i, p i) : ℂ) by simp [ρ, Complex.ofReal_sum], hsum]
    exact Complex.ofReal_one
  · change (ρ ^ α).trace = _
    rw [CFC.rpow_eq_cfc_real hρ.nonneg]
    exact OMA.P_mo_234864.trace_cfc_diagonal p (fun x => x ^ α) hρ.isHermitian
