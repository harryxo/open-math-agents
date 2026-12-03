import OMAStatements.S_mo_350307
import Mathlib

namespace OMA.P_mo_350307

open CategoryTheory CategoryTheory.Limits

private abbrev Ab := AddCommGrpCat.{0}

private def double (A : Ab) : A →+ A :=
  AddMonoidHom.id A + AddMonoidHom.id A

private abbrev twoTorsion (A : Ab) : AddSubgroup A := (double A).ker

private def mapTorsion {A B : Ab} (f : A ⟶ B) : twoTorsion A →+ twoTorsion B where
  toFun x := ⟨f.hom x, by
    have hx : (x : A) + (x : A) = 0 := x.property
    change f.hom x + f.hom x = 0
    rw [← map_add, hx, map_zero]⟩
  map_zero' := Subtype.ext (map_zero f.hom)
  map_add' x y := Subtype.ext (map_add f.hom (x : A) (y : A))

private abbrev obj (A : Ab) : Ab := AddCommGrpCat.of (A × twoTorsion A)

private def mapObj {A B : Ab} (f : A ⟶ B) : obj A ⟶ obj B :=
  AddCommGrpCat.ofHom (f.hom.prodMap (mapTorsion f))

private def T : Ab ⥤ Ab where
  obj := obj
  map := mapObj
  map_id _A := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl)
  map_comp _f _g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl)

private def unitMap (A : Ab) : A ⟶ obj A :=
  AddCommGrpCat.ofHom ((AddMonoidHom.id A).prod 0)

private def unit : 𝟭 Ab ⟶ T where
  app := unitMap
  naturality A B f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change (f.hom x, (0 : twoTorsion B)) = (f.hom x, mapTorsion f 0)
    rw [map_zero]

private def torsionFst (A : Ab) : twoTorsion (obj A) →+ twoTorsion A :=
  mapTorsion (AddCommGrpCat.ofHom (AddMonoidHom.fst A (twoTorsion A)))

-- Discard the nested torsion coordinate and add the two remaining torsion terms.
private def flatten (A : Ab) : obj (obj A) ⟶ obj A :=
  AddCommGrpCat.ofHom {
    toFun := fun x => (x.1.1, x.1.2 + torsionFst A x.2)
    map_zero' := by
      change ((0 : A), (0 : twoTorsion A) + torsionFst A 0) = (0, 0)
      simp
    map_add' := by
      intro x y
      change (x.1.1 + y.1.1, (x.1.2 + y.1.2) + torsionFst A (x.2 + y.2)) =
        (x.1.1 + y.1.1, (x.1.2 + torsionFst A x.2) + (y.1.2 + torsionFst A y.2))
      rw [map_add, add_add_add_comm x.1.2 y.1.2] }

private def multiplication : T ⋙ T ⟶ T where
  app := flatten
  naturality A B f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change (f.hom x.1.1, mapTorsion f x.1.2 + torsionFst B (mapTorsion (mapObj f) x.2)) =
      (f.hom x.1.1, mapTorsion f (x.1.2 + torsionFst A x.2))
    rw [map_add] <;> rfl

private def torsionMonad : CategoryTheory.Monad Ab where
  toFunctor := T
  η := unit
  μ := multiplication
  assoc A := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change ↥(obj (obj (obj A))) at x
    change (x.1.1.1, (x.1.1.2 + torsionFst A x.1.2) +
        torsionFst A (mapTorsion (flatten A) x.2)) =
      (x.1.1.1, x.1.1.2 + torsionFst A (x.1.2 + torsionFst (obj A) x.2))
    rw [map_add, add_assoc] <;> rfl
  left_unit A := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change (x.1, x.2 + torsionFst A 0) = (x.1, x.2)
    rw [map_zero, add_zero]
  right_unit A := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change (x.1, 0 + torsionFst A (mapTorsion (unitMap A) x.2)) = (x.1, x.2)
    rw [zero_add] <;> rfl

private theorem unit_mono (A : Ab) : Mono (unitMap A) := by
  apply (AddCommGrpCat.mono_iff_injective _).2
  intro x y h
  exact congrArg (fun z : obj A => z.1) h

private theorem preserves_monos : T.PreservesMonomorphisms := by
  constructor
  intro A B f hf
  have hInj := (AddCommGrpCat.mono_iff_injective f).1 hf
  apply (AddCommGrpCat.mono_iff_injective _).2
  intro x y h
  change (f.hom x.1, mapTorsion f x.2) = (f.hom y.1, mapTorsion f y.2) at h
  exact Prod.ext (hInj (congrArg Prod.fst h))
    (Subtype.ext (hInj (congrArg (fun z : obj B => (z.2 : B)) h)))

private theorem reflects_monos : T.ReflectsMonomorphisms := by
  constructor
  intro A B f hf
  have hInj := (AddCommGrpCat.mono_iff_injective (T.map f)).1 hf
  apply (AddCommGrpCat.mono_iff_injective _).2
  intro x y h
  have hPair : T.map f (x, 0) = T.map f (y, 0) := Prod.ext h rfl
  exact congrArg (fun z : obj A => z.1) (hInj hPair)

private theorem torsion_free_at_two (A : Ab) (h : IsIso (unitMap A)) (x : A)
    (hx : x + x = 0) : x = 0 := by
  letI : IsIso (unitMap A) := h
  have hSurj := (AddCommGrpCat.epi_iff_surjective (unitMap A)).1 (inferInstance : Epi (unitMap A))
  let torsionElement : twoTorsion A := ⟨x, hx⟩
  obtain ⟨y, hy⟩ := hSurj ((0 : A), torsionElement)
  change (y, (0 : twoTorsion A)) = (0, torsionElement) at hy
  exact (congrArg (fun z : obj A => (z.2 : A)) hy).symm

end OMA.P_mo_350307

open CategoryTheory CategoryTheory.Limits OMA.P_mo_350307

theorem OMA.solution : type_of% @OMA.S_mo_350307.main := by
  let A := AddCommGrpCat.of (ZMod 4)
  let f : A ⟶ A := AddCommGrpCat.ofHom (double A)
  refine ⟨AddCommGrpCat.{0}, inferInstance, inferInstance, inferInstance, torsionMonad,
    unit_mono, preserves_monos, reflects_monos, A, A, f, ?_, ?_⟩
  · let h : obj A ⟶ A :=
      AddCommGrpCat.ofHom ((double A).comp (AddMonoidHom.fst A (twoTorsion A)))
    refine ⟨h, ?_⟩
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change (x.1 + x.1, (0 : twoTorsion A)) = (x.1 + x.1, mapTorsion f x.2)
    exact Prod.ext rfl (Subtype.ext x.2.property.symm)
  · rintro ⟨B, hB, g, k, hFactor⟩
    let one : A := (1 : ZMod 4)
    have hFour : (one + one) + (one + one) = 0 := by decide
    have hDouble : g.hom ((one + one) + (one + one)) = 0 := by rw [hFour, map_zero]
    simp only [map_add] at hDouble
    have hOne : g.hom one = 0 :=
      torsion_free_at_two B hB _ (torsion_free_at_two B hB _ hDouble)
    have hEval := congrArg (fun k : A ⟶ A => k one) hFactor
    change k.hom (g.hom one) = one + one at hEval
    rw [hOne, map_zero] at hEval
    exact (by decide : (0 : ZMod 4) ≠ 1 + 1) hEval
