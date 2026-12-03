import Mathlib

/-!
# Category of separated presheaves over varying sites

Source: https://mathoverflow.net/questions/332787

The question asks whether the full subcategory of separated presheaves is reflective
when the objects include both the site and the presheaf.

Formalization notes:
* A site consists of a bundled category and a Grothendieck topology. The presheaf is a
  contravariant functor valued in types, the Lean model of set-valued presheaves.
* A morphism is the pair specified in the question: a functor between the underlying
  categories and a natural transformation into the restriction of the target presheaf.
  As in the given morphism definition, the functor is unrestricted.
* Separation is relative to the topology of the object. The statement uses
  Mathlib's full subcategory and asks for a left adjoint to its inclusion.
-/

open CategoryTheory

namespace OMA.S_mo_332787

universe v u w

structure SitePresheaf where
  base : Cat.{v, u}
  topology : GrothendieckTopology base
  presheaf : baseᵒᵖ ⥤ Type w

structure Hom (X Y : SitePresheaf.{v, u, w}) where
  base : X.base ⥤ Y.base
  comparison : X.presheaf ⟶ base.op ⋙ Y.presheaf

def Hom.id (X : SitePresheaf.{v, u, w}) : Hom X X :=
  ⟨𝟭 X.base, 𝟙 X.presheaf⟩

def Hom.comp {X Y Z : SitePresheaf.{v, u, w}} (f : Hom X Y) (g : Hom Y Z) :
    Hom X Z :=
  ⟨f.base ⋙ g.base, f.comparison ≫ f.base.op.whiskerLeft g.comparison⟩

instance : Category SitePresheaf.{v, u, w} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by cases f; cases g; cases h; rfl

def separated : ObjectProperty SitePresheaf.{v, u, w} :=
  fun X ↦ Presieve.IsSeparated X.topology X.presheaf

theorem main : Nonempty (Reflective separated.{v, u, w}.ι) := by
  sorry

end OMA.S_mo_332787
