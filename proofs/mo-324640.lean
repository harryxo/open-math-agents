import OMAStatements.S_mo_324640
import Mathlib

namespace OMA.P_mo_324640

open MvPolynomial OMA.S_mo_324640

theorem gM_eq {K : Type} [Field K] (a b c d e x y : K) :
    gM (minorMatrix (cat a b c d e)) x y =
      (c / 6 * e - d / 4 * (d / 4)) * y ^ 4 + 2 * (b / 4 * e - d / 4 * (c / 6)) * y ^ 3 * x +
        (2 * (b / 4 * (d / 4) - c / 6 * (c / 6)) + (a * e - c / 6 * (c / 6))) * y ^ 2 * x ^ 2 +
        2 * (a * (d / 4) - c / 6 * (b / 4)) * y * x ^ 3 +
        (a * (c / 6) - b / 4 * (b / 4)) * x ^ 4 := by
  simp [gM, minorMatrix, cat, Fin.sum_univ_three, Matrix.det_fin_two, Matrix.submatrix,
    Fin.succAbove]
  ring

theorem pd_ofNat {K : Type} [Field K] (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (no_index (OfNat.ofNat n) : MvPolynomial (Fin 2) K) = 0 :=
  (pderiv i).map_natCast n

theorem hess_eval {K : Type} [Field K] (a b c d e x y : K) :
    eval ![x, y] (hessDet (quartic a b c d e)) =
      (12 * a * x ^ 2 + 6 * b * x * y + 2 * c * y ^ 2) *
          (2 * c * x ^ 2 + 6 * d * x * y + 12 * e * y ^ 2) -
        (3 * b * x ^ 2 + 4 * c * x * y + 3 * d * y ^ 2) ^ 2 := by
  simp [hessDet, quartic, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pd_ofNat]
  ring

end OMA.P_mo_324640

theorem OMA.solution : type_of% @OMA.S_mo_324640.main := by
  intro K _ _ a b c d e x y
  rw [OMA.P_mo_324640.gM_eq, OMA.P_mo_324640.hess_eval]
  constructor
  · simp only [OMA.S_mo_324640.explicitH]
    ring
  · ring
