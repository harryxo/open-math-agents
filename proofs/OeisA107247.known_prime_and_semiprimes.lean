import FormalConjectures.OEIS.«107247»

-- SPDX-License-Identifier: Apache-2.0
-- Builds on the existing proof and the smaller-case kernel checks of PR #92334.

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : type_of% @OeisA107247.known_prime_and_semiprimes := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    change _ ≠ 0 ∧ (Nat.primeFactorsList _).length = 2
    decide +kernel
