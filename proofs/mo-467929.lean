import OMAStatements.S_mo_467929
import Mathlib

namespace OMA.P_mo_467929

open Finset OMA.S_mo_467929

variable {n : ℕ} {A : Vertex n → Vertex n → Vertex n → Bool}

private abbrev Match (A : Vertex n → Vertex n → Vertex n → Bool)
    (i : Vertex n) (t : EdgePos n → Mask n) :=
  {p : Lab n // ∀ e, i ∈ (t e).val ↔ entry A i p e = true}

private abbrev Automorphism (A : Vertex n → Vertex n → Vertex n → Bool)
    (i : Vertex n) :=
  {p : Lab n // ∀ x y, A i (p x) (p y) = A i x y}

private theorem mem_column (u : Vertex n → Lab n) (i : Vertex n) (e : EdgePos n) :
    i ∈ column A u e ↔ entry A i (u i) e = true := by
  simp [column]

private theorem fiberwise_ext {x y : Fiberwise A} (hm : x.1 = y.1)
    (hp : ∀ i, (x.2 i).val = (y.2 i).val) : x = y := by
  rcases x with ⟨tx, px⟩
  rcases y with ⟨ty, py⟩
  change tx = ty at hm
  subst ty
  apply congrArg (Sigma.mk tx)
  exact funext fun i => Subtype.ext (hp i)

private def toMasks (u : Coherent A) : Fiberwise A :=
  ⟨fun e => ⟨column A u.val e, u.property e⟩,
    fun i => ⟨u.val i, fun e => mem_column u.val i e⟩⟩

private def fromMasks (z : Fiberwise A) : Coherent A := by
  refine ⟨fun i => (z.2 i).val, fun e => ?_⟩
  have h : column A (fun i => (z.2 i).val) e = (z.1 e).val := by
    ext i
    exact (mem_column _ i e).trans ((z.2 i).property e).symm
  rw [h]
  exact (z.1 e).property

private def coherentEquiv (A : Vertex n → Vertex n → Vertex n → Bool) :
    Coherent A ≃ Fiberwise A where
  toFun := toMasks
  invFun := fromMasks
  left_inv u := Subtype.ext rfl
  right_inv z := by
    apply fiberwise_ext
    · funext e
      apply Subtype.ext
      ext i
      exact (mem_column _ i e).trans ((z.2 i).property e).symm
    · intro i
      rfl

private theorem count_eq (A : Vertex n → Vertex n → Vertex n → Bool) :
    countCoherent A = ∑ t : EdgePos n → Mask n, ∏ i : Vertex n, matchCard A i t := by
  calc
    countCoherent A = Fintype.card (Coherent A) := by
      symm
      exact Fintype.card_subtype _
    _ = Fintype.card (Fiberwise A) := Fintype.card_congr (coherentEquiv A)
    _ = ∑ t : EdgePos n → Mask n, ∏ i : Vertex n, matchCard A i t := by
      rw [Fintype.card_sigma]
      apply sum_congr rfl
      intro t _
      rw [Fintype.card_pi]
      apply prod_congr rfl
      intro i _
      exact Fintype.card_subtype _

private def matchEquiv (i : Vertex n) (t : EdgePos n → Mask n) (p : Match A i t) :
    Automorphism A i ≃ Match A i t where
  toFun q := ⟨p.val.trans q.val, fun e => by
    simpa [entry, q.property] using p.property e⟩
  invFun q := ⟨p.val.symm.trans q.val, fun x y => by
    apply Bool.eq_iff_iff.mpr
    have h := (q.property (p.val.symm x, p.val.symm y)).symm.trans
      (p.property (p.val.symm x, p.val.symm y))
    simpa [entry] using h⟩
  left_inv q := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change q.val (p.val (p.val.symm x)) = q.val x
    rw [Equiv.apply_symm_apply]
  right_inv q := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change q.val (p.val.symm (p.val x)) = q.val x
    rw [Equiv.symm_apply_apply]

private theorem card_dvd (A : Vertex n → Vertex n → Vertex n → Bool)
    (i : Vertex n) (t : EdgePos n → Mask n) :
    automs A i ∣ matchCard A i t := by
  by_cases h : Nonempty (Match A i t)
  · obtain ⟨p⟩ := h
    have h_aut : Fintype.card (Automorphism A i) = automs A i :=
      Fintype.card_subtype _
    have h_match : Fintype.card (Match A i t) = matchCard A i t :=
      Fintype.card_subtype _
    rw [← h_aut, ← h_match, Fintype.card_congr (matchEquiv i t p)]
  · letI : IsEmpty (Match A i t) := not_nonempty_iff.mp h
    have h_match : Fintype.card (Match A i t) = matchCard A i t :=
      Fintype.card_subtype _
    rw [← h_match, Fintype.card_of_isEmpty]
    exact dvd_zero _

end OMA.P_mo_467929

open OMA.S_mo_467929 OMA.P_mo_467929

theorem OMA.solution : type_of% @OMA.S_mo_467929.main := by
  intro n _ A
  refine ⟨⟨coherentEquiv A⟩, count_eq A, ?_⟩
  rw [count_eq A]
  apply Finset.dvd_sum
  intro t _
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact card_dvd A i t
