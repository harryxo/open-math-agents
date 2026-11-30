import OMAStatements.S_mo_449195
import Mathlib

namespace OMA.P_mo_449195

open OMA.S_mo_449195

variable {E : Type} [DecidableEq E]

private def toggle (bar : E → E) (a b x : E) : E :=
  if a = b ∨ b = bar a then x else bar x

private theorem tau_first (bar : E → E) (a b : E) :
    (tau bar a b).1 = toggle bar a b b := by
  by_cases hab : a = b
  · subst b
    simp [tau, toggle]
  by_cases h : b = bar a
  · simp only [tau, toggle, if_neg hab, if_pos h, if_pos (Or.inr h)]
  · simp [tau, toggle, hab, h]

private theorem tau_second (bar : E → E) (a b : E) :
    (tau bar a b).2 = toggle bar a b a := by
  by_cases hab : a = b
  · subst b
    simp [tau, toggle]
  by_cases h : b = bar a
  · simp only [tau, toggle, if_neg hab, if_pos h, if_pos (Or.inr h)]
  · simp [tau, toggle, hab, h]

private theorem orbit_left {bar : E → E} (hbar : Function.Involutive bar) (a b : E) :
    (bar a = b ∨ b = bar (bar a)) ↔ (a = b ∨ b = bar a) := by
  rw [hbar a, or_comm]
  exact or_congr eq_comm eq_comm

private theorem orbit_right {bar : E → E} (hbar : Function.Involutive bar) (a b : E) :
    (a = bar b ∨ bar b = bar a) ↔ (a = b ∨ b = bar a) := by
  have h₁ : a = bar b ↔ b = bar a :=
    ⟨fun h => by rw [h, hbar], fun h => by rw [h, hbar]⟩
  have h₂ : bar b = bar a ↔ a = b :=
    ⟨fun h => (hbar.injective h).symm, fun h => congrArg bar h.symm⟩
  rw [h₁, h₂, or_comm]

private theorem toggle_left {bar : E → E} (hbar : Function.Involutive bar)
    (a b c d x : E) : toggle bar (toggle bar c d a) b x = toggle bar a b x := by
  by_cases h : c = d ∨ d = bar c
  · simp only [toggle, if_pos h]
  · simp only [toggle, if_neg h, orbit_left hbar]

private theorem toggle_right {bar : E → E} (hbar : Function.Involutive bar)
    (a b c d x : E) : toggle bar a (toggle bar c d b) x = toggle bar a b x := by
  by_cases h : c = d ∨ d = bar c
  · simp only [toggle, if_pos h]
  · simp only [toggle, if_neg h, orbit_right hbar]

private theorem toggle_swap {bar : E → E} (hbar : Function.Involutive bar) (a b x : E) :
    toggle bar a b x = toggle bar b a x := by
  have h : b = bar a ↔ a = bar b :=
    ⟨fun h => by rw [h, hbar], fun h => by rw [h, hbar]⟩
  have horbit : (a = b ∨ b = bar a) ↔ (b = a ∨ a = bar b) := or_congr eq_comm h
  by_cases ht : a = b ∨ b = bar a
  · simp only [toggle, if_pos ht, if_pos (horbit.mp ht)]
  · simp only [toggle, if_neg ht, if_neg (fun ht' => ht (horbit.mpr ht'))]

private theorem toggle_cancel {bar : E → E} (hbar : Function.Involutive bar) (a b x : E) :
    toggle bar a b (toggle bar a b x) = x := by
  by_cases h : a = b ∨ b = bar a
  · simp only [toggle, if_pos h]
  · simp only [toggle, if_neg h, hbar x]

private theorem toggle_comm (bar : E → E) (a b c d x : E) :
    toggle bar a b (toggle bar c d x) = toggle bar c d (toggle bar a b x) := by
  by_cases h₁ : a = b ∨ b = bar a <;> by_cases h₂ : c = d ∨ d = bar c <;>
    simp [toggle, h₁, h₂]

private theorem index_ne {n : ℕ} {p q : Fin n} (h : p.val < q.val) : p ≠ q := by
  rintro rfl
  exact (lt_irrefl _) h

end OMA.P_mo_449195

open OMA.S_mo_449195 OMA.P_mo_449195

theorem OMA.solution : type_of% @OMA.S_mo_449195.main := by
  intro E _ bar hbar n
  refine ⟨?_, ?_, ?_⟩
  · intro p q hp x
    have hpq := index_ne (p := p) (q := q) (by omega)
    funext j
    by_cases hjp : j = p
    · subst j
      simp [sigma, hpq, Ne.symm hpq, tau_first, tau_second, toggle_left hbar,
        toggle_right hbar, toggle_swap hbar, toggle_cancel hbar]
    by_cases hjq : j = q
    · subst j
      simp [sigma, hpq, Ne.symm hpq, tau_first, tau_second, toggle_left hbar,
        toggle_right hbar, toggle_swap hbar, toggle_cancel hbar]
    simp [sigma, hjp, hjq]
  · intro p q r hp hq x
    have hpq := index_ne (p := p) (q := q) (by omega)
    have hpr := index_ne (p := p) (q := r) (by omega)
    have hqr := index_ne (p := q) (q := r) (by omega)
    funext j
    by_cases hjp : j = p
    · subst j
      simp [sigma, hpq, hpr, hqr, Ne.symm hpq, Ne.symm hpr, Ne.symm hqr,
        tau_first, tau_second, toggle_left hbar, toggle_right hbar, toggle_comm bar]
    by_cases hjq : j = q
    · subst j
      simp [sigma, hpq, hpr, hqr, Ne.symm hpq, Ne.symm hpr, Ne.symm hqr,
        tau_first, tau_second, toggle_left hbar, toggle_right hbar, toggle_comm bar]
    by_cases hjr : j = r
    · subst j
      simp [sigma, hpq, hpr, hqr, Ne.symm hpq, Ne.symm hpr, Ne.symm hqr,
        tau_first, tau_second, toggle_left hbar, toggle_right hbar, toggle_comm bar]
    simp [sigma, hjp, hjq, hjr]
  · intro p q r s hp hr hqr x
    have hpq := index_ne (p := p) (q := q) (by omega)
    have hpr := index_ne (p := p) (q := r) (by omega)
    have hps := index_ne (p := p) (q := s) (by omega)
    have hqs := index_ne (p := q) (q := s) (by omega)
    have hrs := index_ne (p := r) (q := s) (by omega)
    have hqr' := index_ne hqr
    funext j
    by_cases hpj : j = p
    · subst j
      simp [sigma, hpq, hpr, hps, hqr', hqs]
    by_cases hqj : j = q
    · subst j
      simp [sigma, Ne.symm hpq, hpr, hps, hqr', hqs]
    by_cases hrj : j = r
    · subst j
      simp [sigma, Ne.symm hpr, Ne.symm hqr', Ne.symm hps, Ne.symm hqs]
    by_cases hsj : j = s
    · subst j
      simp [sigma, Ne.symm hpr, Ne.symm hqr', Ne.symm hps, Ne.symm hqs, Ne.symm hrs]
    simp [sigma, hpj, hqj, hrj, hsj]
