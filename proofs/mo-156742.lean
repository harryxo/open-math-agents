import OMAStatements.S_mo_156742
import Mathlib

open Polynomial

noncomputable section

namespace OMA.P_mo_156742

private abbrev generators : Set (Polynomial (ZMod 3)) := {X ^ 3, X ^ 4}

private abbrev Cusp := Algebra.adjoin (ZMod 3) generators

/-- The missing low exponents are preserved by products of the generators. -/
private theorem missing_coefficients {f : Polynomial (ZMod 3)} (hf : f ∈ Cusp) :
    f.coeff 1 = 0 ∧ f.coeff 2 = 0 ∧ f.coeff 5 = 0 := by
  refine Algebra.adjoin_induction (p := fun q _ =>
    q.coeff 1 = 0 ∧ q.coeff 2 = 0 ∧ q.coeff 5 = 0) ?_ ?_ ?_ ?_ hf
  · rintro _ (rfl | rfl) <;> simp [coeff_X_pow]
  · intro r
    simp
  · rintro f g _ _ ⟨hf1, hf2, hf5⟩ ⟨hg1, hg2, hg5⟩
    simp [hf1, hf2, hf5, hg1, hg2, hg5]
  · rintro f g _ _ ⟨hf1, hf2, hf5⟩ ⟨hg1, hg2, hg5⟩
    refine ⟨?_, ?_, ?_⟩
    all_goals
      rw [Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨i, j⟩ hij
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      have h : i = 1 ∨ i = 2 ∨ i = 5 ∨ j = 1 ∨ j = 2 ∨ j = 5 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hf1, hf2, hf5, hg1, hg2, hg5]

end OMA.P_mo_156742

open OMA.P_mo_156742

theorem OMA.solution : type_of% @OMA.S_mo_156742.main := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let x : Cusp := ⟨X ^ 3, Algebra.subset_adjoin (by simp [generators])⟩
  let y : Cusp := ⟨X ^ 4, Algebra.subset_adjoin (by simp [generators])⟩
  have relation : x ^ 4 = y ^ 3 := by
    apply Subtype.ext
    change ((X : Polynomial (ZMod 3)) ^ 3) ^ 4 = (X ^ 4) ^ 3
    simp only [← pow_mul]
  refine ⟨3, Nat.prime_three, Cusp, inferInstance, inferInstance, inferInstance,
    Algebra.FiniteType.adjoin_of_finite (by simp [generators]), x ^ 5, ?_, ?_⟩
  · let d := KaehlerDifferential.D (ZMod 3) Cusp
    change d (x ^ 5) = 0
    have hd : x ^ 3 • d x = 0 := by
      have h := congrArg d relation
      rw [Derivation.leibniz_pow, Derivation.leibniz_pow] at h
      change (4 : ℕ) • (x ^ 3 • d x) = (3 : ℕ) • (y ^ 2 • d y) at h
      simpa only [← Nat.cast_smul_eq_nsmul (ZMod 3), show (↑(4 : ℕ) : ZMod 3) = 1 by decide,
        show (↑(3 : ℕ) : ZMod 3) = 0 by decide, one_smul, zero_smul] using h
    rw [Derivation.leibniz_pow]
    change (5 : ℕ) • (x ^ 4 • d x) = 0
    have hx : x ^ 4 • d x = 0 := calc
      x ^ 4 • d x = (x * x ^ 3) • d x :=
        congrArg (fun a : Cusp => a • d x) (pow_succ' x 3)
      _ = x • (x ^ 3 • d x) := mul_smul x (x ^ 3) (d x)
      _ = 0 := by
        rw [hd]
        first
        | exact smul_zero (A := KaehlerDifferential (ZMod 3) Cusp) x
        | change x • (0 : (KaehlerDifferential.ideal (ZMod 3) Cusp).Cotangent) = 0
          exact smul_zero x
    rw [hx, nsmul_zero]
  · intro g hg
    have hg' := congrArg (fun v : Cusp => (v : Polynomial (ZMod 3))) hg
    change (g : Polynomial (ZMod 3)) ^ 3 = ((X : Polynomial (ZMod 3)) ^ 3) ^ 5 at hg'
    have root : (g : Polynomial (ZMod 3)) = X ^ 5 := by
      apply frobenius_inj (Polynomial (ZMod 3)) 3
      change (g : Polynomial (ZMod 3)) ^ 3 = (X ^ 5) ^ 3
      simpa only [← pow_mul] using hg'
    have h := (missing_coefficients g.property).2.2
    rw [root, coeff_X_pow_self] at h
    exact one_ne_zero h
