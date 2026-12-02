import OMAStatements.S_mo_481527
import Mathlib

namespace OMA.P_mo_481527

open CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

private theorem unit_isLocal (W : MorphismProperty C) (i : D ⥤ C)
    [Reflective i] (h : i.essImage = W.isLocal) (Z : C) :
    W.isLocal.isLocal ((reflectorAdjunction i).unit.app Z) := by
  intro T hT
  have hT' : i.essImage T := by rwa [h]
  let e := (unitCompPartialBijective Z hT').symm
  change Function.Bijective (fun g : i.obj ((reflector i).obj Z) ⟶ T =>
    (reflectorAdjunction i).unit.app Z ≫ g)
  have he : (fun g : i.obj ((reflector i).obj Z) ⟶ T =>
      (reflectorAdjunction i).unit.app Z ≫ g) = ⇑e :=
    funext fun g => (unitCompPartialBijective_symm_apply Z hT' g).symm
  rw [he]
  exact e.bijective

private theorem preserves_local (W V : MorphismProperty C) (i : D ⥤ C)
    [Reflective i] (h : i.essImage = W.isLocal)
    (colocal : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), V f →
      W.isLocal.isLocal.isColocal X ∧ W.isLocal.isLocal.isColocal Y)
    (Z : C) (hZ : V.isLocal Z) : V.isLocal ((reflector i ⋙ i).obj Z) := by
  intro X Y f hf
  let η := (reflectorAdjunction i).unit.app Z
  obtain ⟨hX, hY⟩ := colocal f hf
  have η_local : W.isLocal.isLocal η := unit_isLocal W i h Z
  have left := hZ f hf
  have top := hY η η_local
  have bottom := hX η η_local
  have square : Function.Bijective
      (fun g : Y ⟶ Z => f ≫ (g ≫ η)) := by
    simpa only [Function.comp_def, Category.assoc] using bottom.comp left
  exact (Function.Bijective.of_comp_iff (fun g => f ≫ g) top).mp square

private theorem commute_of_universal_units (P : ObjectProperty C) {F G : C ⥤ C}
    (η : 𝟭 C ⟶ F) (θ : 𝟭 C ⟶ G)
    (hF : ∀ X, P (F.obj X)) (hG : ∀ X, P (G.obj X))
    (hη : ∀ X, P.isLocal (η.app X)) (hθ : ∀ X, P.isLocal (θ.app X)) :
    Nonempty (F ≅ G) := by
  classical
  have exists_app (X : C) : ∃ g : F.obj X ⟶ G.obj X, η.app X ≫ g = θ.app X :=
    (hη X _ (hG X)).2 (θ.app X)
  choose app fac using exists_app
  have app_iso (X : C) : IsIso (app X) := by
    apply (P.isLocal_iff_isIso _ (hF X) (hG X)).1
    apply P.isLocal.of_precomp (η.app X) (app X) (hη X)
    rw [fac]
    exact hθ X
  refine ⟨NatIso.ofComponents (fun X => by letI := app_iso X; exact asIso (app X)) ?_⟩
  intro X Y f
  change F.map f ≫ app Y = app X ≫ G.map f
  apply (hη X _ (hG Y)).1
  change η.app X ≫ F.map f ≫ app Y = η.app X ≫ app X ≫ G.map f
  have natural_η : η.app X ≫ F.map f = f ≫ η.app Y := (η.naturality f).symm
  have natural_θ : f ≫ θ.app Y = θ.app X ≫ G.map f := θ.naturality f
  rw [← Category.assoc, natural_η, Category.assoc, fac, ← Category.assoc, fac, natural_θ]

end OMA.P_mo_481527

open CategoryTheory OMA.P_mo_481527

theorem OMA.solution : type_of% @OMA.S_mo_481527.main := by
  intro C D₁ D₂ _ _ _ W₁ W₂ i₁ i₂ _ _ h₁ h₂ colocal₁ colocal₂
  let F₁ := reflector i₁ ⋙ i₁
  let F₂ := reflector i₂ ⋙ i₂
  let η₁ : 𝟭 C ⟶ F₁ := (reflectorAdjunction i₁).unit
  let η₂ : 𝟭 C ⟶ F₂ := (reflectorAdjunction i₂).unit
  let P : ObjectProperty C := fun X => W₁.isLocal X ∧ W₂.isLocal X
  have own₁ (X : C) : W₁.isLocal (F₁.obj X) := by
    rw [← h₁]
    exact i₁.obj_mem_essImage ((reflector i₁).obj X)
  have own₂ (X : C) : W₂.isLocal (F₂.obj X) := by
    rw [← h₂]
    exact i₂.obj_mem_essImage ((reflector i₂).obj X)
  have h₁₂ (X : C) : P ((F₁ ⋙ F₂).obj X) :=
    ⟨preserves_local W₂ W₁ i₂ h₂ colocal₁ _ (own₁ X), own₂ (F₁.obj X)⟩
  have h₂₁ (X : C) : P ((F₂ ⋙ F₁).obj X) :=
    ⟨own₁ (F₂.obj X), preserves_local W₁ W₂ i₁ h₁ colocal₂ _ (own₂ X)⟩
  have hη₁ (X : C) : P.isLocal (η₁.app X) :=
    fun Y hY => unit_isLocal W₁ i₁ h₁ X Y hY.1
  have hη₂ (X : C) : P.isLocal (η₂.app X) :=
    fun Y hY => unit_isLocal W₂ i₂ h₂ X Y hY.2
  exact commute_of_universal_units P
    (η₁ ≫ Functor.whiskerLeft F₁ η₂) (η₂ ≫ Functor.whiskerLeft F₂ η₁) h₁₂ h₂₁
    (fun X => P.isLocal.comp_mem _ _ (hη₁ X) (hη₂ (F₁.obj X)))
    (fun X => P.isLocal.comp_mem _ _ (hη₂ X) (hη₁ (F₂.obj X)))
