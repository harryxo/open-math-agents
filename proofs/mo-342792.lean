import OMAStatements.S_mo_342792
import Mathlib

namespace OMA.P_mo_342792

open OMA.S_mo_342792

private theorem smul_basepoint {G : Type*} [Group G] (K : Subgroup G) (a : G) :
    a • (QuotientGroup.mk 1 : G ⧸ K) = QuotientGroup.mk a := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

private theorem pushforward_cosets {G H : Type*} [Group G] [Group H] (f : G →* H)
    (K : Subgroup G) : IsOrbitPushforward f K (K.map f) := by
  refine ⟨le_rfl, ?_⟩
  intro Y _ u hu
  let b := u (QuotientGroup.mk 1)
  have fixed (h : H) (hh : h ∈ K.map f) : h • b = b := by
    obtain ⟨a, ha, rfl⟩ := hh
    have hcoset : (QuotientGroup.mk a : G ⧸ K) = QuotientGroup.mk 1 :=
      QuotientGroup.eq.mpr (by simpa using K.inv_mem ha)
    have heq := hu a (QuotientGroup.mk 1)
    rw [smul_basepoint, hcoset] at heq
    exact heq.symm
  let v : H ⧸ K.map f → Y :=
    Quotient.lift (fun h : H => h • b) (by
      intro a c hac
      have hmem : a⁻¹ * c ∈ K.map f := QuotientGroup.leftRel_apply.mp hac
      calc
        a • b = a • ((a⁻¹ * c) • b) := congrArg (a • ·) (fixed _ hmem).symm
        _ = c • b := by rw [← mul_smul, mul_inv_cancel_left])
  have v_mk (h : H) : v (QuotientGroup.mk h) = h • b := rfl
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro h x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, v_mk, v_mk, mul_smul]
  · intro a
    rw [v_mk, ← smul_basepoint K a, hu]
  · intro w hw
    have hw_base : w (QuotientGroup.mk 1) = b := by
      simpa only [map_one] using hw.2 1
    funext x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    calc
      w (QuotientGroup.mk h) = h • w (QuotientGroup.mk 1) := by
        rw [← smul_basepoint (K.map f) h, hw.1]
      _ = v (QuotientGroup.mk h) := by rw [hw_base, v_mk]

private theorem map_period (n k : ℕ) : (period n).map (circleMap k) = period (k * n) := by
  change (Subgroup.zpowers (Multiplicative.ofAdd (n : ℤ))).map (circleMap k) =
    Subgroup.zpowers (Multiplicative.ofAdd ((k * n : ℕ) : ℤ))
  rw [MonoidHom.map_zpowers]
  congr 1 <;> simp [OMA.S_mo_342792.circleMap, Nat.cast_mul]

end OMA.P_mo_342792

open OMA.S_mo_342792 OMA.P_mo_342792

theorem OMA.solution : type_of% @OMA.S_mo_342792.main := by
  constructor
  · intro G H _ _ f K
    exact pushforward_cosets f K
  · intro n k _ _
    rw [← map_period n k]
    exact pushforward_cosets (circleMap k) (period n)
