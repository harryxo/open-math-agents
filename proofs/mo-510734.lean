import OMAStatements.S_mo_510734
import Mathlib

open CategoryTheory
open OMA.S_mo_510734

namespace OMA.P_mo_510734

universe u

theorem naturality_apply {C : Type u} [SmallCategory C] {X Y : C ⥤ Type u}
    (α : X ⟶ Y) {a b : C} (f : a ⟶ b) (x : X.obj a) :
    α.app b (X.map f x) = Y.map f (α.app a x) :=
  congrArg (fun h : X.obj a ⟶ Y.obj b => h x) (α.naturality f)

theorem implications {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) :
    (F.Full ∧ F.Faithful → HasMonicUnit F) ∧ (HasMonicUnit F → F.Faithful) := by
  constructor
  · rintro ⟨hFull, hFaithful⟩ X c
    infer_instance
  · intro h
    constructor
    intro a b f g hfg
    let X : C ⥤ Type u := coyoneda.obj (Opposite.op a)
    let η := F.lanUnit.app X
    have hf := naturality_apply η f (𝟙 a)
    have hg := naturality_apply η g (𝟙 a)
    change η.app b (𝟙 a ≫ f) = (F.lan.obj X).map (F.map f) (η.app a (𝟙 a)) at hf
    change η.app b (𝟙 a ≫ g) = (F.lan.obj X).map (F.map g) (η.app a (𝟙 a)) at hg
    rw [hfg] at hf
    exact (mono_iff_injective _).mp (h X b) (by simpa using hf.trans hg.symm)

theorem unit_mono_of_test {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (X : C ⥤ Type u) (Y : D ⥤ Type u) (α : X ⟶ F ⋙ Y) (c : C)
    (hα : Function.Injective (α.app c)) : Mono ((F.lanUnit.app X).app c) := by
  apply (mono_iff_injective _).mpr
  intro x y h
  apply hα
  let η := F.lanUnit.app X
  let φ := (F.lan.obj X).descOfIsLeftKanExtension η Y α
  have hfac := (F.lan.obj X).descOfIsLeftKanExtension_fac_app η Y α c
  have happ (t : X.obj c) : φ.app (F.obj c) (η.app c t) = α.app c t :=
    congrArg (fun k : X.obj c ⟶ Y.obj (F.obj c) => k t) hfac
  rw [← happ x, ← happ y]
  exact congrArg (φ.app (F.obj c)) h

def toChain : Discrete (Fin 2) ⥤ Fin 2 := Discrete.functor id

theorem toChain_monic : HasMonicUnit toChain := by
  intro X c
  let Y : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj (Σ i, X.obj i)
  let α : X ⟶ toChain ⋙ Y :=
    { app := fun i => TypeCat.ofHom (fun x => ⟨i, x⟩)
      naturality := by
        intro i j f
        have hij : i = j := discreteEquiv.injective (Discrete.eq_of_hom f)
        subst j
        rw [show f = 𝟙 i from Subsingleton.elim _ _]
        simp }
  apply unit_mono_of_test toChain X Y α c
  intro x y h
  change (⟨c, x⟩ : Σ i, X.obj i) = ⟨c, y⟩ at h
  exact eq_of_heq (Sigma.mk.inj h).2

theorem toChain_not_full : ¬ toChain.Full := by
  intro h
  have e : toChain.obj (Discrete.mk (0 : Fin 2)) ⟶ toChain.obj (Discrete.mk 1) :=
    homOfLE (show (0 : Fin 2) ≤ 1 by decide)
  obtain ⟨f, _⟩ := toChain.map_surjective (X := Discrete.mk 0) (Y := Discrete.mk 1) e
  exact (by decide : (0 : Fin 2) ≠ 1) (Discrete.eq_of_hom f)

structure Vertex (addEdge : Bool) where
  index : Fin 4

def vertexLE (addEdge : Bool) (i j : Fin 4) : Prop :=
  i = j ∨ ((i = 1 ∨ i = 3) ∧ (j = 0 ∨ j = 2)) ∨ (addEdge = true ∧ i = 2 ∧ j = 0)

instance (b : Bool) : Preorder (Vertex b) where
  le i j := vertexLE b i.index j.index
  le_refl _ := Or.inl rfl
  le_trans i j k hij hjk := by
    change vertexLE b i.index j.index at hij
    change vertexLE b j.index k.index at hjk
    rcases hij with heq | hsource | hadded
    · rw [heq]
      exact hjk
    · rcases hjk with heq | hsource' | hadded'
      · rw [← heq]
        exact Or.inr (Or.inl hsource)
      · have htarget : j.index ≠ 1 ∧ j.index ≠ 3 := by
          rcases hsource.2 with hj | hj <;> rw [hj] <;> decide
        exact False.elim (hsource'.1.elim htarget.1 htarget.2)
      · exact Or.inr (Or.inl ⟨hsource.1, Or.inl hadded'.2.2⟩)
    · rcases hjk with heq | hsource' | hadded'
      · rw [← heq]
        exact Or.inr (Or.inr hadded)
      · have htarget : j.index ≠ 1 ∧ j.index ≠ 3 := by
          rw [hadded.2.2]
          decide
        exact False.elim (hsource'.1.elim htarget.1 htarget.2)
      · exact False.elim ((by decide : (0 : Fin 4) ≠ 2)
          (hadded.2.2.symm.trans hadded'.2.1))

def fill : Vertex false ⥤ Vertex true :=
  Monotone.functor (f := fun i => ⟨i.index⟩) <| by
    intro i j h
    change vertexLE false i.index j.index at h
    change vertexLE true i.index j.index
    rcases h with heq | hedge | hnew
    · exact Or.inl heq
    · exact Or.inr (Or.inl hedge)
    · cases hnew.1

theorem equal_of_index {b : Bool} {i j : Vertex b} (h : i.index = j.index) : i = j := by
  cases i
  cases j
  cases h
  rfl

theorem one_identity {i j k : Vertex false} (f : i ⟶ j) (g : j ⟶ k) : i = j ∨ j = k := by
  have hf : vertexLE false i.index j.index := leOfHom f
  have hg : vertexLE false j.index k.index := leOfHom g
  have h : i.index = j.index ∨ j.index = k.index := by
    simp only [vertexLE, Bool.false_eq_true, false_and, or_false] at hf hg
    omega
  exact h.imp equal_of_index equal_of_index

def valueMap (i j : Vertex false) : Bool ⟶ Bool :=
  TypeCat.ofHom (if j.index = 0 ∧ i.index ≠ 0 then fun _ => decide (i.index = 3) else id)

theorem valueMap_self (i : Vertex false) : valueMap i i = 𝟙 Bool := by
  have h : ¬ (i.index = 0 ∧ i.index ≠ 0) := fun h => h.2 h.1
  rw [valueMap, if_neg h]
  rfl

def diagram : Vertex false ⥤ Type where
  obj _ := Bool
  map {i j} _ := valueMap i j
  map_id i := valueMap_self i
  map_comp {i j k} f g := by
    change valueMap i k = valueMap i j ≫ valueMap j k
    rcases one_identity f g with h | h
    · subst j
      rw [valueMap_self, Category.id_comp]
    · subst k
      rw [valueMap_self, Category.comp_id]

def vertex (b : Bool) (i : Fin 4) : Vertex b := ⟨i⟩

theorem fill_not_monic : ¬ HasMonicUnit fill := by
  intro h
  let c := vertex false 0
  let l := vertex false 1
  let m := vertex false 2
  let r := vertex false 3
  let a : l ⟶ c := homOfLE (Or.inr (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))
  let b : l ⟶ m := homOfLE (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩))
  let d : r ⟶ m := homOfLE (Or.inr (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩))
  let e : r ⟶ c := homOfLE (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))
  let f : fill.obj m ⟶ fill.obj c := homOfLE (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  let Y := fill.lan.obj diagram
  let η := fill.lanUnit.app diagram
  have h₁ : η.app c false = Y.map (fill.map a) (η.app l false) :=
    naturality_apply η a false
  have h₂ : η.app m false = Y.map (fill.map b) (η.app l false) :=
    naturality_apply η b false
  have h₃ : η.app m false = Y.map (fill.map d) (η.app r false) :=
    naturality_apply η d false
  have h₄ : η.app c true = Y.map (fill.map e) (η.app r false) :=
    naturality_apply η e false
  rw [show fill.map a = fill.map b ≫ f from Subsingleton.elim _ _, Y.map_comp,
    types_comp_apply, ← h₂] at h₁
  rw [show fill.map e = fill.map d ≫ f from Subsingleton.elim _ _, Y.map_comp,
    types_comp_apply, ← h₃] at h₄
  exact Bool.false_ne_true ((mono_iff_injective _).mp (h diagram c) (h₁.trans h₄.symm))

end OMA.P_mo_510734

open OMA.P_mo_510734 in
theorem OMA.solution : type_of% @OMA.S_mo_510734.main := by
  refine ⟨fun F => implications F, ⟨_, _, inferInstance, inferInstance, toChain,
    toChain_monic, toChain_not_full⟩, ⟨_, _, inferInstance, inferInstance, fill, ?_, fill_not_monic⟩⟩
  exact ⟨fun _ => Subsingleton.elim _ _⟩
