import OMAStatements.S_mo_461633
import Mathlib

namespace OMA.P_mo_461633

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.ComposableArrows HomotopicalAlgebra
open OMA.S_mo_461633

universe u

private abbrev Point := Discrete PUnit.{u + 1}
private abbrev pointCat : Cat.{u, u} := Cat.of Point.{u}
private abbrev pointObj : pointCat.{u} := ⟨PUnit.unit⟩
private abbrev Edge := AsSmall.{u} (Fin 2)

private def edgeDown : Edge.{u} ⥤ Fin 2 := AsSmall.down
private def edgeUp : Fin 2 ⥤ Edge.{u} := AsSmall.up
private abbrev src : Edge.{u} := edgeUp.obj 0
private abbrev tgt : Edge.{u} := edgeUp.obj 1
private abbrev edge : src.{u} ⟶ tgt.{u} := edgeUp.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))

private def endpoint : pointCat.{u} ⟶ Cat.of Edge.{u} := (Functor.fromPUnit src).toCatHom
private abbrev generators : MorphismProperty Cat.{u, u} := single endpoint.{u}

private theorem point_eq (x : pointCat.{u}) : x = pointObj :=
  Subsingleton.elim (α := Point.{u}) x pointObj

private theorem point_ext {A : Cat.{u, u}} {F G : pointCat.{u} ⟶ A}
    (h : F.toFunctor.obj pointObj = G.toFunctor.obj pointObj) : F = G := by
  apply Cat.ext
  refine CategoryTheory.Functor.ext (fun x => by simpa only [point_eq x] using h) ?_
  intro x y f
  have hx := point_eq x
  have hy := point_eq y
  subst x
  subst y
  have hf : f = 𝟙 pointObj :=
    @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom pointObj pointObj) _ _
  rw [hf, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  simp [eqToHom_trans]

private theorem edge_ext {A : Cat.{u, u}} {F G : Edge.{u} ⥤ A}
    (h₀ : F.obj src = G.obj src) (h₁ : F.obj tgt = G.obj tgt)
    (h : F.map edge = eqToHom h₀ ≫ G.map edge ≫ eqToHom h₁.symm) : F = G := by
  have w : edgeUp ⋙ F = edgeUp ⋙ G := ComposableArrows.ext₁ h₀ h₁ h
  have hw := congrArg (fun H => edgeDown ⋙ H) w
  exact hw

private theorem generator_lifting {E B : Cat.{u, u}} (p : E ⟶ B) :
    generators.rlp p ↔ LiftsOutgoing p := by
  rw [MorphismProperty.rlp_ofHoms_iff_hasLiftingProperty Unit]
  constructor
  · intro hp e b f
    let upper : pointCat.{u} ⟶ E := (Functor.fromPUnit e).toCatHom
    let lower : Cat.of Edge.{u} ⟶ B := (edgeDown ⋙ ComposableArrows.mk₁ f).toCatHom
    let square : CommSq upper endpoint p lower := ⟨point_ext (by rfl)⟩
    have : square.HasLift := hp.sq_hasLift square
    let lift := square.lift
    have he : lift.toFunctor.obj src = e :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor square.fac_left) pointObj
    have hfun : lift.toFunctor ⋙ p.toFunctor = lower.toFunctor :=
      congrArg Cat.Hom.toFunctor square.fac_right
    have ht : p.toFunctor.obj (lift.toFunctor.obj tgt) = b := Functor.congr_obj hfun tgt
    refine ⟨lift.toFunctor.obj tgt, ht, eqToHom he.symm ≫ lift.toFunctor.map edge, ?_⟩
    have hsrc : p.toFunctor.obj (lift.toFunctor.obj src) = p.toFunctor.obj e :=
      congrArg p.toFunctor.obj he
    have hmap := Functor.congr_hom hfun edge
    change p.toFunctor.map (lift.toFunctor.map edge) = eqToHom hsrc ≫ f ≫ eqToHom ht.symm at hmap
    rw [Functor.map_comp, eqToHom_map, Category.assoc, hmap]
    simp [Category.assoc]
  · intro hp
    constructor
    intro upper lower square
    have he : p.toFunctor.obj (upper.toFunctor.obj pointObj) = lower.toFunctor.obj src :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor square.w) pointObj
    obtain ⟨e', ht, g, hg⟩ := hp (upper.toFunctor.obj pointObj) (lower.toFunctor.obj tgt)
      (eqToHom he ≫ lower.toFunctor.map edge)
    let lift : Cat.of Edge.{u} ⟶ E := (edgeDown ⋙ ComposableArrows.mk₁ g).toCatHom
    refine ⟨⟨lift, point_ext (by rfl), Cat.ext ?_⟩⟩
    apply edge_ext he ht
    change p.toFunctor.map g = eqToHom he ≫ lower.toFunctor.map edge ≫ eqToHom ht.symm
    have hcomp := congrArg (fun k => k ≫ eqToHom ht.symm) hg
    simp [Category.assoc, eqToHom_trans] at hcomp
    exact hcomp

private def codiscrete : Type u ⥤ Cat.{u, u} where
  obj A := Cat.of (ULiftHom.{u} (Codiscrete A))
  map f := (ULiftHom.down ⋙ Codiscrete.functorOfFun f ⋙ ULiftHom.up).toCatHom

private def objectsAdjunction : Cat.objects.{u, u} ⊣ codiscrete.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv C A := TypeCat.homEquiv.trans {
      toFun f := (Codiscrete.functor f ⋙ ULiftHom.up).toCatHom
      invFun F := fun x => (ULiftHom.objDown.{u, u} (C := Codiscrete A) (F.toFunctor.obj x)).as
      right_inv F := by
        apply Cat.ext
        refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
        intros
        rfl }
    homEquiv_naturality_left_symm _ _ := rfl
    homEquiv_naturality_right _ _ := rfl }

private def representPoint : coyoneda.obj (Opposite.op pointCat.{u}) ≅ Cat.objects.{u, u} :=
  NatIso.ofComponents (fun C => Equiv.toIso {
    toFun F := F.toFunctor.obj pointObj
    invFun x := (Functor.fromPUnit x).toCatHom
    left_inv _ := point_ext (by rfl) }) (fun _ => rfl)

private theorem small_object : HasSmallObjectArgument.{u} generators.{u} := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : OrderBot Cardinal.aleph0.{u}.ord.ToType := Cardinal.orderBotAleph0OrdToType
  let : PreservesColimits Cat.objects.{u, u} := objectsAdjunction.leftAdjoint_preservesColimits
  let : PreservesColimits (coyoneda.obj (Opposite.op pointCat.{u})) :=
    preservesColimits_of_natIso representPoint.symm
  refine ⟨.aleph0, inferInstance, inferInstance, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact isSmall_ofHoms _
  · infer_instance
  · infer_instance
  · infer_instance
  · infer_instance
  · intro A B X Y i hi f hf
    cases hi
    infer_instance

private theorem model_exists : ∃ M : ModelCategory Cat.{u, u},
    M.categoryWithFibrations.fibrations = generators.{u}.rlp := by
  let := small_object.{u}
  let : CategoryWithFibrations Cat.{u, u} := ⟨generators.rlp⟩
  let : CategoryWithCofibrations Cat.{u, u} := ⟨generators.rlp.llp⟩
  let : CategoryWithWeakEquivalences Cat.{u, u} := ⟨⊤⟩
  have hc : trivialCofibrations Cat.{u, u} = generators.{u}.rlp.llp := inf_top_eq _
  have hf : trivialFibrations Cat.{u, u} = generators.{u}.rlp := inf_top_eq _
  have : (weakEquivalences Cat.{u, u}).HasTwoOutOfThreeProperty := inferInstanceAs
    (⊤ : MorphismProperty Cat.{u, u}).HasTwoOutOfThreeProperty
  have wfs : IsWeakFactorizationSystem generators.{u}.rlp.llp generators.{u}.rlp :=
    ⟨rlp_llp_rlp _, rfl, inferInstance⟩
  have : IsWeakFactorizationSystem (trivialCofibrations Cat.{u, u}) (fibrations Cat.{u, u}) :=
    hc.symm ▸ wfs
  have : IsWeakFactorizationSystem (cofibrations Cat.{u, u}) (trivialFibrations Cat.{u, u}) :=
    hf.symm ▸ wfs
  exact ⟨ModelCategory.mk' Cat.{u, u}, rfl⟩

end OMA.P_mo_461633

theorem OMA.solution : type_of% @OMA.S_mo_461633.main := by
  obtain ⟨M, hM⟩ := OMA.P_mo_461633.model_exists
  exact ⟨M, fun p => hM.symm ▸ OMA.P_mo_461633.generator_lifting p⟩
