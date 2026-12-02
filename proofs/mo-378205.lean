import OMAStatements.S_mo_378205
import Mathlib

open OMA.S_mo_378205

namespace OMA.P_mo_378205

private abbrev Vec := Fin 3 → ZMod 5
private abbrev G₀ := Multiplicative Vec

private def det3 (x y z : Vec) : ZMod 5 :=
  x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 +
    x 1 * y 2 * z 0 + x 2 * y 0 * z 1 - x 2 * y 1 * z 0

private theorem det3_eq (x y z : Vec) :
    det3 x y z = (Matrix.of ![x, y, z]).det := by
  simp [det3, Matrix.det_fin_three]

private noncomputable def cocycle (x y z : G₀) : UnitAddCircle :=
  ZMod.toAddCircle (det3 x.toAdd y.toAdd z.toAdd)

private theorem cocycle_closed : IsCocycle cocycle := by
  intro w x y z
  simp only [cocycle, ← map_add, ← map_sub, ZMod.toAddCircle_eq_zero]
  change det3 x.toAdd y.toAdd z.toAdd - det3 (w.toAdd + x.toAdd) y.toAdd z.toAdd +
      det3 w.toAdd (x.toAdd + y.toAdd) z.toAdd - det3 w.toAdd x.toAdd (y.toAdd + z.toAdd) +
      det3 w.toAdd x.toAdd y.toAdd = 0
  simp only [det3, Pi.add_apply]
  ring

private noncomputable def alternating {G : Type} (c : G → G → G → UnitAddCircle)
    (x y z : G) : UnitAddCircle :=
  c x y z + c y z x + c z x y - c x z y - c z y x - c y x z

-- Alternating evaluation is zero on every coboundary of an abelian group.
private theorem alternating_coboundary {G : Type} [CommGroup G]
    (b : G → G → UnitAddCircle) (x y z : G) :
    alternating (coboundary b) x y z = 0 := by
  simp only [alternating, coboundary, mul_comm]
  abel

private def e0 : Vec := ![1, 0, 0]
private def e1 : Vec := ![0, 1, 0]
private def e2 : Vec := ![0, 0, 1]

private theorem cocycle_not_coboundary :
    ¬ ∃ b : G₀ → G₀ → UnitAddCircle, ∀ x y z, coboundary b x y z = cocycle x y z := by
  rintro ⟨b, hb⟩
  have h := alternating_coboundary b (Multiplicative.ofAdd e0)
    (Multiplicative.ofAdd e1) (Multiplicative.ofAdd e2)
  simp only [alternating, hb, cocycle, toAdd_ofAdd, ← map_add, ← map_sub,
    ZMod.toAddCircle_eq_zero] at h
  have hdet : det3 e0 e1 e2 + det3 e1 e2 e0 + det3 e2 e0 e1
      - det3 e0 e2 e1 - det3 e2 e1 e0 - det3 e1 e0 e2 = 1 := by decide
  rw [hdet] at h
  exact (by decide : (1 : ZMod 5) ≠ 0) h

private theorem smul_mem (S : Subgroup G₀) {x : Vec} (hx : Multiplicative.ofAdd x ∈ S)
    (a : ZMod 5) : Multiplicative.ofAdd (a • x) ∈ S := by
  have h := S.pow_mem hx a.val
  change Multiplicative.ofAdd (a.val • x) ∈ S at h
  rwa [← Nat.cast_smul_eq_nsmul (ZMod 5), ZMod.natCast_zmod_val] at h

-- An invertible matrix of rows from a subgroup would make every vector a member.
private theorem det_zero_on_subgroup (S : Subgroup G₀) (hS : S ≠ ⊤) (x y z : S) :
    det3 (x : G₀).toAdd (y : G₀).toAdd (z : G₀).toAdd = 0 := by
  rw [det3_eq]
  let M := Matrix.of ![(x : G₀).toAdd, (y : G₀).toAdd, (z : G₀).toAdd]
  change M.det = 0
  by_contra h
  have hr : ∀ i, Multiplicative.ofAdd (M i) ∈ S := by
    intro i
    fin_cases i
    · exact x.property
    · exact y.property
    · exact z.property
  have hv (v : Vec) : Multiplicative.ofAdd (Matrix.vecMul v M) ∈ S := by
    rw [Matrix.vecMul_eq_sum, Fin.sum_univ_three, ofAdd_add, ofAdd_add]
    exact S.mul_mem (S.mul_mem (smul_mem S (hr 0) (v 0)) (smul_mem S (hr 1) (v 1)))
      (smul_mem S (hr 2) (v 2))
  have hunit : IsUnit M.det := by
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact isUnit_iff_ne_zero.mpr h
  apply hS
  apply eq_top_iff.mpr
  intro g _
  have hg := hv (Matrix.vecMul g.toAdd M⁻¹)
  rwa [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M hunit, Matrix.vecMul_one, ofAdd_toAdd] at hg

private theorem card_G₀ : Nat.card G₀ = 125 := by
  simp [G₀, Vec, Nat.card_eq_fintype_card]

private theorem G₀_not_cyclic : ¬ IsCyclic G₀ := by
  intro hc
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
  have hp : g ^ 5 = 1 := by
    change (5 • g.toAdd : Vec) = 0
    ext i
    change (5 • g.toAdd i : ZMod 5) = 0
    simp [nsmul_eq_mul, show (5 : ZMod 5) = 0 by decide]
  have hd := orderOf_dvd_of_pow_eq_one hp
  rw [hg, card_G₀] at hd
  norm_num at hd

end OMA.P_mo_378205

open OMA.P_mo_378205

theorem OMA.solution : type_of% @OMA.S_mo_378205.main := by
  refine ⟨G₀, inferInstance, inferInstance, ?_, cocycle, cocycle_closed,
    cocycle_not_coboundary, ?_⟩
  · rintro ⟨_, hc | ⟨n, hn, ⟨e⟩⟩⟩
    · exact G₀_not_cyclic hc
    · have _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
      have hcard := Nat.card_congr e.toEquiv
      rw [card_G₀, Nat.card_eq_fintype_card, QuaternionGroup.card] at hcard
      omega
  · intro S hS
    refine ⟨fun _ _ => 0, ?_⟩
    intro x y z
    simp [coboundary, cocycle, det_zero_on_subgroup S hS x y z]
