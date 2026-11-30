import OMAStatements.S_mo_132762
import Mathlib

namespace OMA.P_mo_132762

open Polynomial

lemma eval_restrict (f : MvPolynomial (Fin 2) ℂ) (g : Fin 2 → ℂ[X]) (t : ℂ) :
    (MvPolynomial.eval₂ Polynomial.C g f).eval t =
      MvPolynomial.eval (fun i => (g i).eval t) f := by
  have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) Polynomial.C g f
  rw [Polynomial.coe_evalRingHom] at h
  rw [h]
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
    ext a
    simp
  rw [hc]
  rfl

lemma const_of_no_root (p : ℂ[X]) (h : ∀ t, p.eval t ≠ 0) (t : ℂ) :
    p.eval t = p.eval 0 := by
  have hdeg : p.degree ≤ 0 := by
    by_contra hd
    push Not at hd
    obtain ⟨z, hz⟩ := Complex.exists_root hd
    exact h z hz
  rw [Polynomial.eq_C_of_degree_le_zero hdeg]
  simp

lemma no_poly (f : MvPolynomial (Fin 2) ℂ)
    (hf : ∀ x : Fin 2 → ℂ, MvPolynomial.eval x f = 0 ↔ (x 0 = 0 ∧ x 1 = 0)) : False := by
  have hv : ∀ a b : ℂ, MvPolynomial.eval ![a, b] f = 0 ↔ (a = 0 ∧ b = 0) := by
    intro a b
    simpa using hf ![a, b]
  have key : ∀ (g : Fin 2 → ℂ[X]) (t : ℂ),
      (MvPolynomial.eval₂ Polynomial.C g f).eval t =
        MvPolynomial.eval ![(g 0).eval t, (g 1).eval t] f := by
    intro g t
    rw [eval_restrict]
    have hfun : (fun i => (g i).eval t) = ![(g 0).eval t, (g 1).eval t] := by
      funext i
      fin_cases i <;> simp
    rw [hfun]
  -- vertical lines away from the origin
  have h1 : ∀ s : ℂ, s ≠ 0 → ∀ t : ℂ,
      MvPolynomial.eval ![s, t] f = MvPolynomial.eval ![s, 0] f := by
    intro s hs t
    have := const_of_no_root (MvPolynomial.eval₂ Polynomial.C ![Polynomial.C s, X] f)
      (by
        intro u
        rw [key]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, eval_C, eval_X]
        intro h0
        exact hs ((hv s u).1 h0).1) t
    rw [key, key] at this
    simpa using this
  -- the horizontal line at height 1
  have h2 : ∀ s : ℂ, MvPolynomial.eval ![s, 1] f = MvPolynomial.eval ![0, 1] f := by
    intro s
    have := const_of_no_root (MvPolynomial.eval₂ Polynomial.C ![X, Polynomial.C 1] f)
      (by
        intro u
        rw [key]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, eval_C, eval_X]
        intro h0
        exact one_ne_zero ((hv u 1).1 h0).2) s
    rw [key, key] at this
    simpa using this
  set p : ℂ[X] := MvPolynomial.eval₂ Polynomial.C ![X, Polynomial.C 0] f with hp
  have hpe : ∀ s, p.eval s = MvPolynomial.eval ![s, 0] f := by
    intro s
    rw [hp, key]
    simp
  have hinf : Set.Infinite {s : ℂ | p.eval s = (Polynomial.C (MvPolynomial.eval ![0, 1] f)).eval s} := by
    have hsub : ({0}ᶜ : Set ℂ) ⊆ {s : ℂ | p.eval s = (Polynomial.C (MvPolynomial.eval ![0, 1] f)).eval s} := by
      intro s hs
      have hs' : s ≠ 0 := hs
      simp only [Set.mem_setOf_eq, eval_C]
      rw [hpe, ← h1 s hs' 1, h2]
    exact Set.Infinite.mono hsub (Set.finite_singleton 0).infinite_compl
  have hpC := Polynomial.eq_of_infinite_eval_eq _ _ hinf
  have h00 : p.eval 0 = MvPolynomial.eval ![0, 1] f := by
    rw [hpC]
    simp
  rw [hpe] at h00
  have hz : MvPolynomial.eval ![(0 : ℂ), 0] f = 0 := (hv 0 0).2 ⟨rfl, rfl⟩
  have hnz : MvPolynomial.eval ![(0 : ℂ), 1] f ≠ 0 := by
    intro h0
    exact one_ne_zero ((hv 0 1).1 h0).2
  exact hnz (h00 ▸ hz)

end OMA.P_mo_132762

theorem OMA.solution : type_of% @OMA.S_mo_132762.main := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h ℂ ⊥ Ideal.isPrime_bot
    apply OMA.P_mo_132762.no_poly f
    intro x
    simpa [Ideal.mem_bot] using hf x
  · intro h
    obtain ⟨f, hf⟩ := h ℂ ⊥ Ideal.isPrime_bot
    apply OMA.P_mo_132762.no_poly (MvPolynomial.map (Int.castRingHom ℂ) f)
    intro x
    have hx := hf x
    simp only [Ideal.mem_bot] at hx
    rw [MvPolynomial.eval_map]
    rw [MvPolynomial.aeval_def, algebraMap_int_eq] at hx
    exact hx
