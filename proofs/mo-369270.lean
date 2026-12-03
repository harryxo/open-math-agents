import OMAStatements.S_mo_369270
import Mathlib

namespace OMA.P_mo_369270

open CategoryTheory MorphismProperty OMA.S_mo_369270

universe u

private def DiscreteOrder (T : Type u) := T

private instance (T : Type u) : PartialOrder (DiscreteOrder T) where
  le := Eq
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ => Eq.trans
  le_antisymm := fun _ _ h _ => h

private def fromDiscrete {T B : Type u} [PartialOrder B] (f : T → B) :
    DiscreteOrder T →o B where
  toFun := f
  monotone' := by
    intro x y h
    change x = y at h
    cases h
    exact le_rfl

private def sumHom {A B C : Type u} [PartialOrder A] [PartialOrder B] [PartialOrder C]
    (f : A →o C) (g : B →o C) : A ⊕ B →o C where
  toFun := Sum.elim f g
  monotone' := by
    intro a b h
    change Sum.LiftRel (· ≤ ·) (· ≤ ·) a b at h
    cases h with
    | inl h => exact f.monotone h
    | inr h => exact g.monotone h

private instance : surjections.{u}.IsStableUnderRetracts where
  of_retract {_ _ _ _ f g} r hg := by
    change Function.Surjective g at hg
    intro y
    obtain ⟨z, hz⟩ := hg (r.i.right y)
    refine ⟨r.r.left z, ?_⟩
    calc
      f (r.r.left z) = r.r.right (g z) := ConcreteCategory.congr_hom r.r_w z
      _ = y := by
        rw [hz]
        exact ConcreteCategory.congr_hom r.retract_right y

private instance : orderEmbeddings.{u}.IsStableUnderRetracts where
  of_retract {_ _ _ _ f g} r hg := by
    intro x y hxy
    have hw (z : _) : g (r.i.left z) = r.i.right (f z) :=
      ConcreteCategory.congr_hom r.i_w z
    have h : g (r.i.left x) ≤ g (r.i.left y) := by
      rw [hw x, hw y]
      exact r.i.right.hom.monotone hxy
    have hr (z : _) : r.r.left (r.i.left z) = z :=
      ConcreteCategory.congr_hom r.retract_left z
    simpa only [hr] using r.r.left.hom.monotone (hg h)

-- Adjoin an isolated point above each element of the target to factor through a surjection.
private instance : HasFactorization surjections.{u}.llp surjections.{u} where
  nonempty_mapFactorizationData {A B} f := by
    let Z := PartOrd.of (A ⊕ DiscreteOrder B)
    let i : A ⟶ Z := PartOrd.ofHom ⟨Sum.inl, Sum.inl_mono⟩
    let p : Z ⟶ B := PartOrd.ofHom (sumHom f.hom (fromDiscrete id))
    refine ⟨{ Z := Z, i := i, p := p, fac := PartOrd.ext (fun _ => rfl)
              hi := ?_, hp := fun y => ⟨Sum.inr y, rfl⟩ }⟩
    intro X Y q hq
    change Function.Surjective q at hq
    obtain ⟨s, hs⟩ := hq.hasRightInverse
    refine ⟨fun {a} {b} sq => ?_⟩
    let d : Z ⟶ X := PartOrd.ofHom
      (sumHom a.hom (fromDiscrete (fun y => s (b (Sum.inr y)))))
    refine ⟨⟨⟨d, PartOrd.ext (fun _ => rfl), ?_⟩⟩⟩
    apply PartOrd.ext
    intro z
    cases z with
    | inl x => exact ConcreteCategory.congr_hom sq.w x
    | inr y => exact hs (b (Sum.inr y))

-- The image with the induced order gives the orthogonal factorization.
private instance : HasFactorization surjections.{u} orderEmbeddings.{u} where
  nonempty_mapFactorizationData {A B} f := by
    let Z := PartOrd.of (Set.range (fun x : A => f x))
    let i : A ⟶ Z := PartOrd.ofHom
      ⟨fun x => ⟨f x, ⟨x, rfl⟩⟩, fun _ _ h => f.hom.monotone h⟩
    let p : Z ⟶ B := PartOrd.ofHom ⟨Subtype.val, fun _ _ h => h⟩
    refine ⟨{ Z := Z, i := i, p := p, fac := PartOrd.ext (fun _ => rfl)
              hi := ?_, hp := fun _ _ h => h }⟩
    rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩

private theorem uniqueDiagonal {A B X Y : PartOrd.{u}} {e : A ⟶ B} {m : X ⟶ Y}
    (he : surjections e) (hm : orderEmbeddings m) {f : A ⟶ X} {g : B ⟶ Y}
    (sq : CommSq f e m g) :
    ∃! d : B ⟶ X, e ≫ d = f ∧ d ≫ m = g := by
  have hm_inj : Function.Injective m := by
    intro x y h
    exact le_antisymm (hm h.le) (hm h.ge)
  change Function.Surjective e at he
  obtain ⟨s, hs⟩ := he.hasRightInverse
  have hval (b : B) : m (f (s b)) = g b := by
    have h := ConcreteCategory.congr_hom sq.w (s b)
    change m (f (s b)) = g (e (s b)) at h
    simpa only [hs b] using h
  let d : B ⟶ X := PartOrd.ofHom
    { toFun := fun b => f (s b)
      monotone' := fun b b' h => hm (by rw [hval b, hval b']; exact g.hom.monotone h) }
  have hd : d ≫ m = g := PartOrd.ext hval
  refine ⟨d, ⟨?_, hd⟩, ?_⟩
  · apply PartOrd.ext
    intro a
    apply hm_inj
    exact (hval (e a)).trans (ConcreteCategory.congr_hom sq.w a).symm
  · intro d' hd'
    apply PartOrd.ext
    intro b
    exact hm_inj (ConcreteCategory.congr_hom (hd'.2.trans hd.symm) b)

private theorem weakPair :
    IsWeakFactorizationSystem surjections.{u}.llp surjections.{u} :=
  IsWeakFactorizationSystem.mk' _ _ (fun _ _ hi hp => hi _ hp)

private theorem orthogonalPair :
    IsWeakFactorizationSystem surjections.{u} orderEmbeddings.{u} := by
  apply IsWeakFactorizationSystem.mk'
  intro A B X Y e m he hm
  refine ⟨fun {f} {g} sq => ?_⟩
  obtain ⟨d, hd, _⟩ := uniqueDiagonal he hm sq
  exact ⟨⟨⟨d, hd.1, hd.2⟩⟩⟩

end OMA.P_mo_369270

open OMA.P_mo_369270 in
theorem OMA.solution : type_of% @OMA.S_mo_369270.main :=
  ⟨weakPair, orthogonalPair, uniqueDiagonal⟩
