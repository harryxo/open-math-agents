import Mathlib

/-!
# OEIS A399300: attainment of the congruence bound for the n-th Goldbach prime

Source: https://oeis.org/A399300
Definition of the bound: https://oeis.org/A398545

Under the Hardy-Littlewood prime k-tuple conjecture, a(n) exists for all n.

Formalization notes:
* For a finite set of offsets P, admissibility means that for each prime r there is a
  residue that no p in P represents modulo r. The qualitative prime k-tuple conjecture
  is written for the translates N - p, which correspond to the integer shifts -p.
  The lower bound B expresses that those translates occur for arbitrarily large N.
* The one-based sequence A398545(n) is the least possible maximum of an n-element
  set of odd primes missing a residue modulo each prime r ≤ n. Equivalently, it is
  the least upper bound m that permits such a set of primes in 3 through m.
* The Goldbach primes are the smaller summands p in representations N = p + (N - p)
  by two primes. The n-th one equals m exactly when m is a Goldbach prime and the
  prefix through m has cardinality n.
* A399300(n) is the least even N with this property for m = A398545(n).
  The theorem asserts existence of this least N for each positive index.
-/

namespace OMA.S_oeis_a399300

/-- The set P misses some residue modulo r. -/
def MissesResidue (P : Finset ℕ) (r : ℕ) : Prop :=
  ∃ t ∈ Finset.range r, ∀ p ∈ P, p % r ≠ t

/-- The qualitative Hardy-Littlewood prime k-tuple conjecture for translates N - p. -/
def PrimeTuplesConjecture : Prop :=
  ∀ P : Finset ℕ, P.Nonempty → (∀ r : ℕ, r.Prime → MissesResidue P r) →
    ∀ B : ℕ, ∃ N > B, ∀ p ∈ P, (N - p).Prime

/-- The congruence conditions permit an n-element set of odd primes bounded by m. -/
def Permits (n m : ℕ) : Prop :=
  ∃ P ∈ ((Finset.range (m + 1)).filter (fun p => 3 ≤ p ∧ p.Prime)).powersetCard n,
    ∀ r ∈ Finset.range (n + 1), r.Prime → MissesResidue P r

/-- The A398545 bound, indexed from 1. -/
noncomputable def congruenceBound (n : ℕ) : ℕ :=
  sInf {m : ℕ | Permits n m}

/-- The Goldbach primes of N up to and including m. -/
def goldbachPrefix (N m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter (fun p => p.Prime ∧ p ≤ N / 2 ∧ (N - p).Prime)

/-- The n-th smallest Goldbach prime of the even number N is A398545(n). -/
def Attains (n N : ℕ) : Prop :=
  Even N ∧ congruenceBound n ∈ goldbachPrefix N (congruenceBound n) ∧
    (goldbachPrefix N (congruenceBound n)).card = n

theorem main : PrimeTuplesConjecture → ∀ n : ℕ, 1 ≤ n →
    ∃ N : ℕ, IsLeast {N : ℕ | Attains n N} N := by
  sorry

end OMA.S_oeis_a399300
