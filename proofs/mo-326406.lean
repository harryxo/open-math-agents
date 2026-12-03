import OMAStatements.S_mo_326406
import Mathlib

namespace OMA.P_mo_326406

open DihedralGroup Multiplicative

private abbrev G := DihedralGroup 4 × Multiplicative (ZMod 2)

private def D : Finset G :=
  {(r 0, ofAdd 0), (r 0, ofAdd 1), (r 1, ofAdd 0),
   (r 3, ofAdd 0), (sr 0, ofAdd 0), (sr 2, ofAdd 1)}

private theorem difference_count :
    ∀ g : G, g ≠ 1 → ((D.product D).filter (fun p => p.1 * p.2⁻¹ = g)).card = 2 := by
  decide +kernel

end OMA.P_mo_326406

open OMA.P_mo_326406 DihedralGroup Multiplicative in
theorem OMA.solution : type_of% @OMA.S_mo_326406.main := by
  refine ⟨G, inferInstance, inferInstance, inferInstance, D, 2,
    by decide, by decide +kernel, by decide +kernel, difference_count, by decide +kernel,
    ⟨(r 1, ofAdd 0), (sr 0, ofAdd 0), by decide +kernel⟩⟩
