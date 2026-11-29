import OMAStatements.S_arxiv_2510_22385
import Mathlib

namespace OMA.P_arxiv_2510_22385

open OMA.S_arxiv_2510_22385

private def evaluation : Fin 2 → ℕ := ![1, 2]

private theorem evaluation_q : evaluation 0 = 1 := rfl
private theorem evaluation_t : evaluation 1 = 2 := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem tree_value : MvPolynomial.eval evaluation (treeEnumerator 4) = 288 := by
  simp only [treeEnumerator, map_sum, apply_ite, map_mul, map_pow, MvPolynomial.eval_X,
    evaluation_q, evaluation_t, one_pow, one_mul, map_zero]
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem parking_value : MvPolynomial.eval evaluation (parkingEnumerator 4) = 290 := by
  simp only [parkingEnumerator, map_sum, apply_ite, map_mul, map_pow, MvPolynomial.eval_X,
    evaluation_q, evaluation_t, one_pow, one_mul, map_zero]
  decide

end OMA.P_arxiv_2510_22385

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_22385.main := by
  refine ⟨4, by decide, ?_⟩
  intro h
  have heq := congrArg (MvPolynomial.eval OMA.P_arxiv_2510_22385.evaluation) h
  rw [OMA.P_arxiv_2510_22385.tree_value, OMA.P_arxiv_2510_22385.parking_value] at heq
  omega
