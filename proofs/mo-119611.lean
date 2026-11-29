import OMAStatements.S_mo_119611
import Mathlib

open scoped ArithmeticFunction.sigma

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  have checked : ∀ i : Fin 300,
      (σ 1 (σ 1 (i.val + 1) - (i.val + 1)) = i.val + 1 ↔
        i.val + 1 = 4 ∨ i.val + 1 = 8 ∨ i.val + 1 = 32 ∨ i.val + 1 = 128) := by
    decide +kernel
  intro n hpos hbound
  have hi : n - 1 < 300 := by omega
  have hn : n - 1 + 1 = n := by omega
  simpa only [hn] using checked ⟨n - 1, hi⟩
