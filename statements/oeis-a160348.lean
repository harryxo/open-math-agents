import Mathlib

/-!
# OEIS A160348: Collatz orbit labels

Source: https://oeis.org/A160348

If the (3x+1)-Collatz conjecture is true, then this sequence is a permutation of the
nonnegative integers.

Formalization notes

* A nonnegative index `n` represents the positive odd integer `2*n+1`. The odd
  successor of that integer is the odd part of `3*n+2`, since the full odd step is
  `3*(2*n+1)+1 = 2*(3*n+2)`. Taking the odd part divides out the exact power of
  two. The conjecture is expressed in its accelerated odd form, where reaching
  the integer 1 means reaching index 0.
* Label index 0 with 0. Process starting indices in increasing order. For each
  start, follow its orbit and give the new indices the next unused labels in
  order from the root back toward the start. This is the rule in the OEIS
  example. Reversing the orbit and filtering out the previously labeled indices
  implements stopping at the first previously labeled index.
* Each list of labeled indices is in label order. Thus `a h n` is the zero-based
  position of index `n` after processing starts through `n`. A permutation of the
  nonnegative integers is `Function.Bijective`.
-/

namespace OMA.S_oeis_a160348

def parent (n : ℕ) : ℕ :=
  let m := 3 * n + 2
  (m / 2 ^ m.factorization 2 - 1) / 2

def Collatz : Prop := ∀ n : ℕ, ∃ k : ℕ, (parent^[k]) n = 0

/-- The orbit from the root to the start when the root is first reached after `k` steps. -/
def orbit (n k : ℕ) : List ℕ :=
  ((List.range (k + 1)).map fun j => (parent^[j]) n).reverse

/-- Assign the next unused labels in the order of the new orbit entries. -/
def extend (seen path : List ℕ) : List ℕ :=
  seen ++ (path.dedup.filter fun n => n ∉ seen)

/-- The indices labeled after processing starts from 0 through the given index. -/
noncomputable def catalog (h : Collatz) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => extend (catalog h n) (orbit (n + 1) (Nat.find (h (n + 1))))

/-- A160348(n), under the Collatz hypothesis. -/
noncomputable def a (h : Collatz) (n : ℕ) : ℕ :=
  (catalog h n).idxOf n

theorem main : ∀ h : Collatz, Function.Bijective (a h) := by
  sorry

end OMA.S_oeis_a160348
