import OMAStatements.S_mo_55024
import Mathlib

namespace OMA.P_mo_55024

open Subgroup

/-- Conjugation on a normal subgroup of order divisible by p has a nonidentity fixed point. -/
private theorem central_order_p {Q : Type*} [Group Q] [Finite Q] {p : ℕ} [Fact p.Prime]
    (hQ : IsPGroup p Q) (N : Subgroup Q) [N.Normal] (hdvd : p ∣ Nat.card N) :
    ∃ C : Subgroup Q, C ≤ N ∧ C ≤ center Q ∧ Nat.card C = p := by
  have hfixed : (1 : N) ∈ MulAction.fixedPoints (ConjAct Q) N := by
    exact MulAction.mem_fixedPoints.mpr fun g => smul_one g
  have hConj : IsPGroup p (ConjAct Q) := hQ.of_equiv ConjAct.toConjAct
  obtain ⟨b, hb, hbne⟩ := hConj.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hdvd hfixed
  have hbcenter : (b : Q) ∈ center Q := by
    rw [mem_center_iff]
    intro g
    have hg := congrArg (fun z : N => (z : Q))
      (MulAction.mem_fixedPoints.mp hb (ConjAct.toConjAct g))
    change g * (b : Q) * g⁻¹ = (b : Q) at hg
    exact mul_inv_eq_iff_eq_mul.mp hg
  let Z : Subgroup Q := N ⊓ center Q
  have hbZ : (b : Q) ∈ Z := ⟨b.property, hbcenter⟩
  have : Nontrivial Z := ⟨⟨1, ⟨b, hbZ⟩, fun h =>
    hbne (Subtype.ext (congrArg (fun z : Z => (z : Q)) h))⟩⟩
  have hZdvd : p ∣ Nat.card Z :=
    ((hQ.to_subgroup Z).card_eq_or_dvd).resolve_left Finite.one_lt_card.ne'
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hZdvd
  refine ⟨zpowers (a : Q), zpowers_le.mpr a.property.1, zpowers_le.mpr a.property.2, ?_⟩
  rw [Nat.card_zpowers, Subgroup.orderOf_coe, ha]

/-- Lift a central subgroup of order p from the quotient by J. -/
private theorem extend_chain {Q : Type*} [Group Q] [Finite Q] {p n i : ℕ} [Fact p.Prime]
    (hQ : IsPGroup p Q) (J K : Subgroup Q) [J.Normal] [K.Normal]
    (hJK : J ≤ K) (hJ : Nat.card J = p ^ i) (hK : Nat.card K = p ^ n) (hi : i < n) :
    ∃ T : Subgroup Q, T.Normal ∧ J ≤ T ∧ T ≤ K ∧ J.relIndex T = p ∧
      Nat.card T = p ^ (i + 1) ∧ ∀ g x : Q, x ∈ T → g * x * g⁻¹ * x⁻¹ ∈ J := by
  let f := QuotientGroup.mk' J
  have hfker : f.ker = J := QuotientGroup.ker_mk' J
  have hfsurj : Function.Surjective f := QuotientGroup.mk'_surjective J
  have hpow : p ^ i * p ∣ Nat.card K := by
    rw [hK, ← pow_succ]
    exact pow_dvd_pow p (Nat.succ_le_of_lt hi)
  have hmul := relIndex_mul_relIndex (⊥ : Subgroup Q) J K bot_le hJK
  rw [relIndex_bot_left, relIndex_bot_left, hJ] at hmul
  rw [← hmul] at hpow
  have hdiv : p ∣ J.relIndex K := (Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : p.Prime).pos _)).mp hpow
  have hmapdiv : p ∣ Nat.card (K.map f) := by
    rwa [← relIndex_ker, hfker]
  have : (K.map f).Normal := Subgroup.Normal.map inferInstance f hfsurj
  obtain ⟨C, hCN, hcentral, hC⟩ := central_order_p (hQ.to_quotient J) (K.map f) hmapdiv
  have hconj (g x : Q ⧸ J) (hx : x ∈ C) : g * x * g⁻¹ = x :=
    mul_inv_eq_iff_eq_mul.mpr (mem_center_iff.mp (hcentral hx) g)
  have hnormal : C.Normal := ⟨fun x hx g => by rwa [hconj g x hx]⟩
  let T := C.comap f
  have hJT : J ≤ T := by
    rw [← hfker, ← MonoidHom.comap_bot]
    exact Subgroup.comap_mono bot_le
  have hTK : T ≤ K := by
    have h := Subgroup.comap_mono (f := f) hCN
    rwa [Subgroup.comap_map_eq, hfker, sup_of_le_left hJK] at h
  have hindex : J.relIndex T = p := by
    rw [← hfker, relIndex_ker, Subgroup.map_comap_eq_self_of_surjective hfsurj C, hC]
  refine ⟨T, hnormal.comap f, hJT, hTK, hindex, ?_, ?_⟩
  · have h := relIndex_mul_relIndex (⊥ : Subgroup Q) J T bot_le hJT
    rwa [relIndex_bot_left, relIndex_bot_left, hJ, hindex, ← pow_succ, eq_comm] at h
  · intro g x hx
    have hfx : f x ∈ C := hx
    rw [← hfker, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv, map_mul,
      hconj (f g) (f x) hfx, mul_inv_cancel]

private theorem central_chain {Q : Type*} [Group Q] [Finite Q] {p n : ℕ} [Fact p.Prime]
    (hQ : IsPGroup p Q) (K : Subgroup Q) [K.Normal] (hK : Nat.card K = p ^ n) :
    ∃ F : ℕ → Subgroup Q, F 0 = ⊥ ∧ F n = K ∧ (∀ i, (F i).Normal) ∧ (∀ i, F i ≤ K) ∧
      ∀ i < n, F i ≤ F (i + 1) ∧ (F i).relIndex (F (i + 1)) = p ∧
        ∀ g x : Q, x ∈ F (i + 1) → g * x * g⁻¹ * x⁻¹ ∈ F i := by
  classical
  have build : ∀ m ≤ n, ∃ F : ℕ → Subgroup Q, F 0 = ⊥ ∧ Nat.card (F m) = p ^ m ∧
      (∀ i, (F i).Normal) ∧ (∀ i, F i ≤ K) ∧
        ∀ i < m, F i ≤ F (i + 1) ∧ (F i).relIndex (F (i + 1)) = p ∧
          ∀ g x : Q, x ∈ F (i + 1) → g * x * g⁻¹ * x⁻¹ ∈ F i := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ => ⊥, rfl, by simp, fun _ => inferInstance, fun _ => bot_le,
        fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨F, hF0, hFm, hFnorm, hFle, hFstep⟩ := ih (Nat.le_of_succ_le hm)
      have : (F m).Normal := hFnorm m
      obtain ⟨T, hTnorm, hFT, hTK, hindex, hcard, hcentral⟩ :=
        extend_chain hQ (F m) K (hFle m) hFm hK (Nat.lt_of_succ_le hm)
      let F' := Function.update F (m + 1) T
      have hnew : F' (m + 1) = T := Function.update_self _ _ _
      have hkeep (i) (hi : i ≠ m + 1) : F' i = F i := Function.update_of_ne hi _ _
      have hzero : F' 0 = ⊥ := (hkeep 0 (by omega)).trans hF0
      refine ⟨F', hzero, hnew.symm ▸ hcard, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = m + 1
        · rw [hi, hnew]
          exact hTnorm
        · rw [hkeep i hi]
          exact hFnorm i
      · intro i
        by_cases hi : i = m + 1
        · rw [hi, hnew]
          exact hTK
        · rw [hkeep i hi]
          exact hFle i
      · intro i hi
        rw [hkeep i (by omega)]
        by_cases him : i = m
        · rw [him, hnew]
          exact ⟨hFT, hindex, hcentral⟩
        · rw [hkeep (i + 1) (by omega)]
          exact hFstep i (by omega)
  obtain ⟨F, h0, hcard, hnorm, hle, hstep⟩ := build n le_rfl
  exact ⟨F, h0, Subgroup.eq_of_le_of_card_ge (hle n) (hK.trans hcard.symm).le, hnorm, hle, hstep⟩

end OMA.P_mo_55024

open OMA.P_mo_55024

theorem OMA.solution : type_of% @OMA.S_mo_55024.main := by
  intro G _ _ p n hp _ hG P hP
  have : Fact p.Prime := ⟨hp⟩
  let Q := G ⋊[P.subtype] P
  let f : G →* Q := SemidirectProduct.inl
  let K := f.range
  have hf : Function.Injective f := SemidirectProduct.inl_injective
  have : Finite Q := Finite.of_equiv (G × P) SemidirectProduct.equivProd.symm
  have : K.Normal := by
    change f.range.Normal
    rw [show f.range = (SemidirectProduct.rightHom : Q →* P).ker from
      SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  have hQ : IsPGroup p Q := IsPGroup.of_card (n := n + k) (by
    rw [SemidirectProduct.card, hG, hk, pow_add])
  have hK : Nat.card K = p ^ n :=
    (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm.trans hG
  obtain ⟨F, h0, hn, hnorm, hle, hstep⟩ := central_chain hQ K hK
  refine ⟨fun i => (F i).comap f, ?_, ?_, fun i => (hnorm i).comap f, ?_⟩
  · change (F 0).comap f = ⊥
    rw [h0, MonoidHom.comap_bot, f.ker_eq_bot hf]
  · change (F n).comap f = ⊤
    rw [hn]
    exact f.comap_range_self
  · intro i hi
    obtain ⟨hinc, hindex, hcentral⟩ := hstep i hi
    refine ⟨Subgroup.comap_mono hinc, ?_, ?_⟩
    · rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self (hle (i + 1))]
      exact hindex
    · intro u x hx
      let g : Q := SemidirectProduct.inr u
      have h := hcentral g (f x) hx
      change f ((u : MulAut G) x * x⁻¹) ∈ F i
      have haction : f ((u : MulAut G) x) = g * f x * g⁻¹ := by
        have hconj := SemidirectProduct.inl_aut (φ := P.subtype) u x
        rw [map_inv] at hconj
        exact hconj
      rw [map_mul, map_inv, haction]
      exact h
