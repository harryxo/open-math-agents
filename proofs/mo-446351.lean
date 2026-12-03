import OMAStatements.S_mo_446351
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory Topology

theorem OMA.solution : type_of% @OMA.S_mo_446351.main := by
  intro S
  letI := Over.cartesianMonoidalCategory S
  dsimp only
  intro G X hG hX
  let act : G ⊗ X ⟶ X := ModObj.smul (M := G) (X := X)
  let proj : G ⊗ X ⟶ X := snd G X
  have hbase : act.left ≫ X.hom = proj.left ≫ X.hom := act.w.trans proj.w.symm
  let π := coequalizer.π act.left proj.left
  let Q := Over.mk (coequalizer.desc X.hom hbase)
  let q : X ⟶ Q := Over.homMk π (coequalizer.π_desc _ _)
  refine ⟨Q, q, ?_, ?_, ?_⟩
  · exact TopCat.isQuotientMap_of_isColimit_cofork
      (Cofork.ofπ π (coequalizer.condition act.left proj.left))
      (coequalizerIsCoequalizer act.left proj.left)
  · exact Over.OverMorphism.ext (coequalizer.condition _ _)
  · intro Y f hf
    have hf' : act.left ≫ f.left = proj.left ≫ f.left :=
      congrArg (fun m : G ⊗ X ⟶ Y => m.left) hf
    let k := coequalizer.desc f.left hf'
    have hk : π ≫ k = f.left := coequalizer.π_desc _ _
    have hw : k ≫ Y.hom = Q.hom := by
      have hq : π ≫ Q.hom = X.hom := coequalizer.π_desc _ _
      apply coequalizer.hom_ext
      change π ≫ (k ≫ Y.hom) = π ≫ Q.hom
      rw [← Category.assoc, hk, f.w, hq]
    refine ⟨Over.homMk k hw, Over.OverMorphism.ext hk, ?_⟩
    intro d hd
    have hd' : π ≫ d.left = f.left := congrArg (fun m : X ⟶ Y => m.left) hd
    exact Over.OverMorphism.ext (coequalizer.hom_ext (hd'.trans hk.symm))
