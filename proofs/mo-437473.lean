import OMAStatements.S_mo_437473
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_437473.main := by
  intro C _ T S φ
  constructor
  · rintro ⟨unit, mul⟩
    let f : MonadHom T S :=
      { app := φ.app
        naturality := φ.naturality
        app_η := unit
        app_μ := fun X => by simpa only [Category.assoc] using mul X }
    refine ⟨f, fun _ => rfl, ?_⟩
    intro g hg
    apply MonadHom.ext' g f
    funext X
    exact hg X
  · rintro ⟨f, hf, _⟩
    constructor
    · intro X
      simpa only [hf] using f.app_η X
    · intro X
      simpa only [hf, Category.assoc] using f.app_μ X
