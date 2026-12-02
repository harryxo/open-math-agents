import OMAStatements.S_mo_349714
import Mathlib

namespace OMA.P_mo_349714

open OMA.S_mo_349714

universe u

def killedByFiniteNilpotent {G : Type u} [Group G] (x : G) : Prop :=
  ∀ (K : Type u) [Group K] [Finite K] [Group.IsNilpotent K]
    (f : G →* K), f x = 1

def residual {G : Type u} [Group G] (H : Subgroup G) : Subgroup G where
  carrier := {x | ∃ hx : x ∈ H, killedByFiniteNilpotent (⟨x, hx⟩ : H)}
  one_mem' := by
    refine ⟨H.one_mem, ?_⟩
    intro K group finite nilpotent f
    exact f.map_one
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨H.mul_mem ha hb, ?_⟩
    intro K group finite nilpotent f
    change f ((⟨a, ha⟩ : H) * (⟨b, hb⟩ : H)) = 1
    rw [map_mul, ha' K f, hb' K f, one_mul]
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨H.inv_mem ha, ?_⟩
    intro K group finite nilpotent f
    change f ((⟨a, ha⟩ : H)⁻¹) = 1
    rw [map_inv, ha' K f, inv_one]

theorem residual_le {G : Type u} [Group G] (H : Subgroup G) : residual H ≤ H := by
  rintro x ⟨hx, _⟩
  exact hx

theorem residual_le_comap {G A : Type u} [Group G] [Group A] (f : G →* A)
    {H : Subgroup G} {J : Subgroup A} (h : H ≤ J.comap f) :
    residual H ≤ (residual J).comap f := by
  rintro x ⟨hx, hx'⟩
  change f x ∈ residual J
  refine ⟨h hx, ?_⟩
  intro K group finite nilpotent φ
  let ψ : H →* J := (f.comp H.subtype).codRestrict J (fun y => h y.property)
  exact hx' K (φ.comp ψ)

theorem residual_le_of_finite_factor {G : Type u} [Group G] {H J : Subgroup G}
    (h : FiniteNilpotentFactor H J) : residual H ≤ J := by
  obtain ⟨_, normal, finite, nilpotent⟩ := h
  letI := normal
  letI := finite
  letI := nilpotent
  rintro x ⟨hx, hx'⟩
  have hkill := hx' (H ⧸ J.subgroupOf H) (QuotientGroup.mk' (J.subgroupOf H))
  exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff (⟨x, hx⟩ : H)).mp hkill)

def series (G : Type u) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | i + 1 => residual (series G i)

theorem series_characteristic (G : Type u) [Group G] (i : ℕ) :
    (series G i).Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro φ
  induction i with
  | zero =>
    intro x _
    exact Subgroup.mem_top (φ x)
  | succ i ih => exact residual_le_comap φ.toMonoidHom ih

theorem series_le_comap_of_bound {G A : Type u} [Group G] [Group A]
    (f : G →* A) (C : ℕ → Subgroup A) (h0 : C 0 = ⊤) (n : ℕ)
    (hC : ∀ i < n, FiniteNilpotentFactor (C i) (C (i + 1))) :
    series G n ≤ (C n).comap f := by
  induction n with
  | zero =>
    intro x _
    change f x ∈ C 0
    rw [h0]
    exact Subgroup.mem_top _
  | succ n ih =>
    have hprev := ih (fun i hi => hC i (Nat.lt_succ_of_lt hi))
    exact (residual_le_comap f hprev).trans
      (Subgroup.comap_mono (residual_le_of_finite_factor (hC n (Nat.lt_succ_self n))))

theorem residual_factor {G : Type u} [Group G] (H : Subgroup G)
    (h : (residual H).Characteristic) : ResiduallyFiniteNilpotentFactor H (residual H) := by
  letI := h
  refine ⟨residual_le H, inferInstance, ?_⟩
  intro a ha
  by_contra hseparate
  apply ha
  refine ⟨a.property, ?_⟩
  intro K group finite nilpotent f
  by_contra hfa
  apply hseparate
  refine ⟨K, group, finite, nilpotent, f, ?_, hfa⟩
  intro t ht
  obtain ⟨_, hkill⟩ := Subgroup.mem_subgroupOf.mp ht
  exact MonoidHom.mem_ker.mpr (hkill K f)

end OMA.P_mo_349714

open OMA.S_mo_349714 OMA.P_mo_349714

theorem OMA.solution : type_of% @OMA.S_mo_349714.main := by
  intro G _ h _ hres hbound
  have hEnd : series G h = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    by_contra hnon
    have hxne : x ≠ 1 := fun heq => hnon (Subgroup.mem_bot.mpr heq)
    obtain ⟨N, normal, finite, _, hxN⟩ := hres x hxne
    letI := normal
    obtain ⟨C, h0, hlast, _, hC⟩ := (hbound N normal finite).2
    have hm : QuotientGroup.mk' N x ∈ C h :=
      series_le_comap_of_bound (QuotientGroup.mk' N) C h0 h hC hx
    rw [hlast] at hm
    exact hxN ((QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp hm))
  refine ⟨series G, rfl, hEnd, fun i _ => series_characteristic G i, ?_⟩
  intro i _
  exact residual_factor (series G i) (series_characteristic G (i + 1))
