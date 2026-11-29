import OMAStatements.S_mo_481509
import Mathlib

namespace OMA.P_mo_481509

private def position {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ)

private noncomputable def mass {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (p : Fin n × Fin n) : ℝ :=
  if p.1 < p.2 then
    if i = p.1 then 1
    else if i = p.2 then W p.1 p.2 / (position p.1 - position p.2) ^ 2
    else 0
  else 0

private theorem mass_product_eq_zero {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hij : i < j) {p : Fin n × Fin n} (hp : p ≠ (i, j)) :
    mass W i p * mass W j p = 0 := by
  by_cases hordered : p.1 < p.2
  · by_contra hprod
    have hi : i = p.1 ∨ i = p.2 := by
      by_contra! h
      exact hprod (by simp [mass, h.1, h.2])
    have hj : j = p.1 ∨ j = p.2 := by
      by_contra! h
      exact hprod (by simp [mass, h.1, h.2])
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · omega
    · exact hp (Prod.ext hi.symm hj.symm)
    · omega
    · omega
  · simp [mass, hordered]

private theorem representation_of_lt {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hij : i < j) :
    W i j = (∑ p : Fin n × Fin n, mass W i p * mass W j p) *
      (position i - position j) ^ 2 := by
  rw [Finset.sum_eq_single (i, j)]
  · have hne : i ≠ j := ne_of_lt hij
    have hpos : position i < position j := by
      change (i.val : ℝ) < (j.val : ℝ)
      exact_mod_cast (show i.val < j.val from hij)
    simp only [mass, hij, if_true, hne.symm, if_false, one_mul]
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_lt hpos)))).symm
  · intro p _ hp
    exact mass_product_eq_zero W hij hp
  · simp

end OMA.P_mo_481509

open OMA.P_mo_481509

theorem OMA.solution : type_of% @OMA.S_mo_481509.main := by
  intro n W hsym hdiag
  refine ⟨n * n, 1, (fun i k => mass W i (finProdFinEquiv.symm k)), (fun i _ => position i), ?_⟩
  intro i j
  change W i j = (∑ k : Fin (n * n),
    mass W i (finProdFinEquiv.symm k) * mass W j (finProdFinEquiv.symm k)) *
    (∑ _ : Fin 1, (position i - position j) ^ 2)
  rw [Fin.sum_univ_one, finProdFinEquiv.symm.sum_comp (fun p => mass W i p * mass W j p)]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact representation_of_lt W hij
  · simp [hdiag]
  · rw [hsym i j, representation_of_lt W hji]
    rw [show (position j - position i) ^ 2 = (position i - position j) ^ 2 by ring]
    simp only [mul_comm (mass W j _) (mass W i _)]
