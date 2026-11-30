import OMAStatements.S_mo_242803
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_242803.main := by
  intro C _ _ _ J _ S X Y P f g a b _ squares
  refine IsPushout.mk' ?_ ?_ ?_
  · apply biproduct.hom_ext'
    intro j
    simpa only [Category.assoc, biproduct.ι_map_assoc, biproduct.ι_map] using
      congrArg (fun q => q ≫ biproduct.ι P j) (squares j).w
  · intro T l r ha hb
    apply biproduct.hom_ext'
    intro j
    apply (squares j).hom_ext
    · simpa only [biproduct.ι_map_assoc] using
        congrArg (fun q => biproduct.ι X j ≫ q) ha
    · simpa only [biproduct.ι_map_assoc] using
        congrArg (fun q => biproduct.ι Y j ≫ q) hb
  · intro T left right h
    have hcomponent (j : J) :
        f j ≫ biproduct.ι X j ≫ left = g j ≫ biproduct.ι Y j ≫ right := by
      simpa only [biproduct.ι_map_assoc] using
        congrArg (fun q => biproduct.ι S j ≫ q) h
    let descend (j : J) := (squares j).desc
      (biproduct.ι X j ≫ left) (biproduct.ι Y j ≫ right) (hcomponent j)
    refine ⟨biproduct.desc descend, ?_, ?_⟩
    · apply biproduct.hom_ext'
      intro j
      simp only [biproduct.ι_map_assoc, biproduct.ι_desc, descend, IsPushout.inl_desc]
    · apply biproduct.hom_ext'
      intro j
      simp only [biproduct.ι_map_assoc, biproduct.ι_desc, descend, IsPushout.inr_desc]
