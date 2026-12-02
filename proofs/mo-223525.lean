import OMAStatements.S_mo_223525
import Mathlib

namespace OMA.P_mo_223525

open OMA.S_mo_223525

-- World w sees each smaller natural number. All atoms are false at every world.
private def holds (w : ℕ) : Formula → Prop
  | .atom _ => False
  | .falsum => False
  | .imp p q => holds w p → holds w q
  | .conj p q => holds w p ∧ holds w q
  | .box p => ∀ v < w, holds v p

private theorem propositionalValue_iff_holds (w : ℕ) (p : Formula) :
    propositionalValue (holds w) p ↔ holds w p := by
  induction p <;> simp [propositionalValue, holds, *]

private theorem sound {withCoNec : Bool} {p : Formula} (d : Derivable withCoNec p) :
    ∀ w : ℕ, holds w p := by
  induction d with
  | tautology p hp =>
    intro w
    exact (propositionalValue_iff_holds w p).mp (hp (holds w))
  | distribution p q =>
    intro w hpq hp v hv
    exact hpq v hv (hp v hv)
  | loeb p =>
    intro w h
    have atPredecessor (v : ℕ) : v < w → holds v p := by
      induction v using Nat.strong_induction_on with
      | h v ih =>
        intro hv
        exact h v hv (fun u hu => ih u hu (lt_trans hu hv))
    exact atPredecessor
  | modusPonens _ _ ihImp ihAnte =>
    exact fun w => ihImp w (ihAnte w)
  | necessitation _ ih =>
    exact fun _ v _ => ih v
  | coNecessitation _ _ ih =>
    exact fun w => ih (w + 1) w (Nat.lt_succ_self w)

end OMA.P_mo_223525

open OMA.S_mo_223525 OMA.P_mo_223525

theorem OMA.solution : type_of% @OMA.S_mo_223525.main := by
  intro Γ h
  have fixedPoint (w : ℕ) : holds w Γ ↔ (holds w Γ.box → False) :=
    ⟨(sound h w).1, (sound h w).2⟩
  have rootBox : holds 0 Γ.box := by
    intro v hv
    exact (Nat.not_lt_zero v hv).elim
  have rootFalse : ¬ holds 0 Γ := fun hΓ => (fixedPoint 0).mp hΓ rootBox
  have successorTrue : holds 1 Γ :=
    (fixedPoint 1).mpr (fun hb => rootFalse (hb 0 Nat.zero_lt_one))
  exact ⟨fun hd => rootFalse (sound hd 0), fun hd => sound hd 1 successorTrue⟩
