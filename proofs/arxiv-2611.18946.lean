import OMAStatements.S_arxiv_2611_18946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18946.main := by
  intro ι charge flow start n hstep i
  have hsum : (∑ k ∈ Finset.range n, flow i (start + k + 1)) =
      charge i start - charge i (start + n) := by
    calc
      _ = ∑ k ∈ Finset.range n, (charge i (start + k) - charge i (start + k + 1)) := by
        apply Finset.sum_congr rfl
        intro k hk
        linarith only [hstep i k (Finset.mem_range.mp hk)]
      _ = _ := by
        simpa only [Nat.add_zero, Nat.add_assoc] using
          Finset.sum_range_sub' (fun k => charge i (start + k)) n
  exact ⟨hsum, fun hterminal => by rw [hsum, hterminal, sub_self]⟩
