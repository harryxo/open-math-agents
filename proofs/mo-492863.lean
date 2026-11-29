import OMAStatements.S_mo_492863
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_492863

namespace OMA.P_mo_492863

universe u

variable {G : Type u} [Group G] {X Y Z : Action (Type u) G}

private theorem initial_iff_empty (Z : Action (Type u) G) :
    Nonempty (IsInitial Z) ↔ IsEmpty Z.V :=
  (IsInitial.isInitialIffObj (Action.forget (Type u) G) Z).nonempty_congr.trans
    (Types.initial_iff_empty Z.V)

private theorem mono_pullback_snd_iff (f : X ⟶ Y) (p : Z ⟶ Y) :
    Mono (pullback.snd f p) ↔
      ∀ (z : Z.V) (a b : X.V), f.hom a = p.hom z → f.hom b = p.hom z → a = b := by
  let F := Action.forget (Type u) G
  let t := F.map (pullback.fst f p)
  let s := F.map (pullback.snd f p)
  have hpb : IsPullback t s (F.map f) (F.map p) :=
    (IsPullback.of_hasPullback f p).map F
  constructor
  · intro hm z a b ha hb
    let _ : Mono (pullback.snd f p) := hm
    have hmono : Mono s := F.map_mono (pullback.snd f p)
    have hinj := (mono_iff_injective s).1 hmono
    obtain ⟨x, hxa, hxz⟩ := Types.exists_of_isPullback hpb a z ha
    obtain ⟨y, hyb, hyz⟩ := Types.exists_of_isPullback hpb b z hb
    have hxy := hinj (hxz.trans hyz.symm)
    exact hxa.symm.trans ((congrArg (fun w => t w) hxy).trans hyb)
  · intro h
    apply F.mono_of_mono_map
    apply (mono_iff_injective s).2
    intro x y hxy
    apply Types.ext_of_isPullback hpb _ hxy
    exact h (s x) (t x) (t y) (ConcreteCategory.congr_hom hpb.w x)
      ((ConcreteCategory.congr_hom hpb.w y).trans (congrArg (fun z => p.hom z) hxy.symm))

private def orbitMap (y : Y.V) : Action.leftRegular G ⟶ Y where
  hom := ↾fun g => Y.ρ g y
  comm := fun g => by
    ext h
    change G at h
    change Y.ρ (g * h) y = Y.ρ g (Y.ρ h y)
    rw [map_mul] <;> rfl

private theorem equivariant (f : X ⟶ Y) (g : G) (x : X.V) :
    f.hom (X.ρ g x) = Y.ρ g (f.hom x) :=
  ConcreteCategory.congr_hom (f.comm g) x

end OMA.P_mo_492863

open OMA.P_mo_492863

theorem OMA.solution : type_of% @OMA.S_mo_492863.main := by
  intro G _ X Y f
  classical
  constructor
  · intro hf Z p hm
    apply (initial_iff_empty Z).2
    refine ⟨fun z => ?_⟩
    obtain ⟨a, b, hab, ha, hb⟩ := hf (p.hom z)
    exact hab ((mono_pullback_snd_iff f p).1 hm z a b ha hb)
  · intro hf y
    by_contra h
    have huniq (a b : X.V) (ha : f.hom a = y) (hb : f.hom b = y) : a = b := by
      by_contra hne
      exact h ⟨a, b, hne, ha, hb⟩
    let p := orbitMap y
    have hp : Mono (pullback.snd f p) := by
      apply (mono_pullback_snd_iff f p).2
      intro g a b ha hb
      change G at g
      change f.hom a = Y.ρ g y at ha
      change f.hom b = Y.ρ g y at hb
      have hinv {x : X.V} (hx : f.hom x = Y.ρ g y) :
          f.hom (X.ρ g⁻¹ x) = y := by
        rw [equivariant, hx]
        exact Action.ρ_inv_self_apply g y
      have heq := huniq _ _ (hinv ha) (hinv hb)
      calc
        a = X.ρ g (X.ρ g⁻¹ a) := (Action.ρ_self_inv_apply g a).symm
        _ = X.ρ g (X.ρ g⁻¹ b) := congrArg (fun w => X.ρ g w) heq
        _ = b := Action.ρ_self_inv_apply g b
    have he := (initial_iff_empty (Action.leftRegular G)).1
      (hf (Action.leftRegular G) p hp)
    exact he.false (1 : G)
