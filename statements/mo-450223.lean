import Mathlib

/-!
# Elliptic curve classes of square discriminant over a finite field

Source: https://mathoverflow.net/questions/450223

Over a finite field of size $q$ with characteristic greater than three and $q\equiv 1\pmod 3$,
the question asks how many isomorphism classes of elliptic curves have square discriminant.

Formalization notes:
* A curve in short Weierstrass form is represented by its pair of coefficients $(a,b)$.
  The discriminant is $-16(4a^3+27b^2)$, and the type of models requires it to be nonzero and square.
* The isomorphisms over the ground field are represented by the given action of its units, with
  weights four and six on the coefficients. The orbit quotient therefore counts isomorphism classes.
* The answer is $q+3+\gcd(4,q-1)/2$, which is $q+5$ if $q\equiv1\pmod4$ and $q+4$ otherwise.
-/

namespace OMA.S_mo_450223

/-- Discriminant of the short Weierstrass equation with coefficients `a,b`. -/
def disc {F : Type*} [Field F] (a b : F) : F := -16 * (4 * a ^ 3 + 27 * b ^ 2)

/-- Nonsingular coefficient pairs with square discriminant. -/
def Models (F : Type*) [Field F] :=
  {ab : F × F // disc ab.1 ab.2 ≠ 0 ∧ IsSquare (disc ab.1 ab.2)}

instance (F : Type*) [Field F] : MulAction Fˣ (Models F) where
  smul u ab := by
    let a := ab.1.1
    let b := ab.1.2
    have h : disc ((u : F) ^ 4 * a) ((u : F) ^ 6 * b) = ((u : F) ^ 6) ^ 2 * disc a b := by
      unfold disc
      ring
    refine ⟨((u : F) ^ 4 * a, (u : F) ^ 6 * b), ?_⟩
    change disc _ _ ≠ 0 ∧ IsSquare (disc _ _)
    rw [h]
    refine ⟨mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 6 u.ne_zero)) ab.2.1, ?_⟩
    exact (show IsSquare (((u : F) ^ 6) ^ 2) from ⟨(u : F) ^ 6, by ring⟩).mul ab.2.2
  one_smul ab := by
    apply Subtype.ext
    change ((↑(1 : Fˣ) : F) ^ 4 * ab.1.1, (↑(1 : Fˣ) : F) ^ 6 * ab.1.2) = ab.1
    simp
  mul_smul u v ab := by
    apply Subtype.ext
    change ((↑(u * v) : F) ^ 4 * ab.1.1, (↑(u * v) : F) ^ 6 * ab.1.2) =
      ((u : F) ^ 4 * ((v : F) ^ 4 * ab.1.1), (u : F) ^ 6 * ((v : F) ^ 6 * ab.1.2))
    simp [mul_pow, mul_assoc]

theorem main : ∀ (F : Type) [Field F] [Fintype F], 3 < ringChar F →
    Fintype.card F % 3 = 1 →
    Nat.card (MulAction.orbitRel.Quotient Fˣ (Models F)) =
      Fintype.card F + 3 + Nat.gcd 4 (Fintype.card F - 1) / 2 := by
  sorry

end OMA.S_mo_450223
