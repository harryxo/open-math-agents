import OMAStatements.S_mo_393400
import Mathlib

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open DerivedCategory Pretriangulated CategoryTheory.Category

universe u v

namespace OMA.P_mo_393400

private theorem column_and_pushout {D : Type u} [Category.{v} D] [Abelian D]
    {S : ShortComplex D} (hS : S.ShortExact)
    {Y X Z : D} {i : Y ⟶ X} {p : X ⟶ S.X₁} {hi : i ≫ p = 0}
    (hleft : (ShortComplex.mk i p hi).ShortExact)
    {j : X ⟶ Z} {q : Z ⟶ S.X₃} {hj : j ≫ q = 0}
    (htop : (ShortComplex.mk j q hj).ShortExact)
    {k : Z ⟶ S.X₂} (w : j ≫ k = p ≫ S.f) (wq : k ≫ S.g = q) :
    ∃ hk : (i ≫ j) ≫ k = 0,
      (ShortComplex.mk (i ≫ j) k hk).ShortExact ∧ IsPushout j p k S.f := by
  let L := ShortComplex.mk i p hi
  let T := ShortComplex.mk j q hj
  have : Mono i := hleft.mono_f
  have : Epi p := hleft.epi_g
  have : Mono j := htop.mono_f
  have : Epi q := htop.epi_g
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  let φ : T ⟶ S := ShortComplex.homMk p k (𝟙 _) w.symm (by simpa using wq)
  have : Epi φ.τ₁ := ‹Epi p›
  have : Epi φ.τ₃ := inferInstanceAs (Epi (𝟙 S.X₃))
  have : Epi T.g := ‹Epi q›
  have : Epi k := ShortComplex.epi_τ₂_of_exact_of_epi φ hS.exact
  have hk : (i ≫ j) ≫ k = 0 := by rw [assoc, w, ← assoc, hi, zero_comp]
  let V := ShortComplex.mk (i ≫ j) k hk
  have hkernel : IsLimit (KernelFork.ofι (i ≫ j) hk) := by
    apply KernelFork.IsLimit.ofι'
    intro W a ha
    have haq : a ≫ q = 0 := by rw [← wq, ← assoc, ha, zero_comp]
    have : Mono T.f := ‹Mono j›
    let b := htop.exact.lift a haq
    have hb : b ≫ j = a := htop.exact.lift_f a haq
    have hbp : b ≫ p = 0 := by
      rw [← cancel_mono S.f, assoc, ← w, ← assoc, hb, ha, zero_comp]
    have : Mono L.f := ‹Mono i›
    exact ⟨hleft.exact.lift b hbp, by rw [← assoc, hleft.exact.lift_f b hbp, hb]⟩
  have hV : V.ShortExact := ShortComplex.ShortExact.mk' (V.exact_of_f_is_kernel hkernel)
    (inferInstanceAs (Mono (i ≫ j))) ‹Epi k›
  refine ⟨hk, hV, IsPushout.of_isColimit' ⟨w⟩ ?_⟩
  apply PushoutCocone.isColimitAux'
  intro s
  have huv : j ≫ s.inl = p ≫ s.inr := s.condition
  have hzero : (i ≫ j) ≫ s.inl = 0 := by rw [assoc, huv, ← assoc, hi, zero_comp]
  have : Epi V.g := ‹Epi k›
  let l := hV.exact.desc s.inl hzero
  have hl : k ≫ l = s.inl := hV.exact.g_desc s.inl hzero
  refine ⟨l, hl, ?_, ?_⟩
  · change S.f ≫ l = s.inr
    rw [← cancel_epi p, ← assoc, ← w, assoc, hl, huv]
  · intro m hm _
    exact (cancel_epi k).mp (hm.trans hl.symm)

end OMA.P_mo_393400

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_393400.main := by
  intro D _ _ S hS Y X i p hi hleft
  let := HasExt.standard D
  intro hExt
  let := HasDerivedCategory.standard D
  let F := singleFunctor D 0
  let H := homologyFunctor D 0
  obtain ⟨e, he⟩ := hExt.surjective hS.extClass
  have he' : e.hom ≫ (F.map p)⟦(1 : ℤ)⟧' = hS.singleδ := by
    have h := congrArg (fun x : Ext S.X₃ S.X₁ 1 => x.hom) he
    simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀,
      ShortComplex.ShortExact.extClass_hom] at h
    exact h
  obtain ⟨M, f, g, hT⟩ := distinguished_cocone_triangle₂ e.hom
  let T := Triangle.mk f g e.hom
  obtain ⟨m, hm₁, hm₂⟩ :=
    complete_distinguished_triangle_morphism₂ T hS.singleTriangle hT
      hS.singleTriangle_distinguished (F.map p) (𝟙 (F.obj S.X₃)) (by
        change e.hom ≫ (F.map p)⟦(1 : ℤ)⟧' = 𝟙 (F.obj S.X₃) ≫ hS.singleδ
        rw [id_comp]
        exact he')
  change M ⟶ F.obj S.X₂ at m
  change f ≫ m = F.map p ≫ F.map S.f at hm₁
  change g ≫ 𝟙 (F.obj S.X₃) = m ≫ F.map S.g at hm₂
  rw [comp_id] at hm₂
  let ε := singleFunctorCompHomologyFunctorIso D 0
  let Z := H.obj M
  let j : X ⟶ Z := (ε.app X).inv ≫ H.map f
  let q : Z ⟶ S.X₃ := H.map g ≫ (ε.app S.X₃).hom
  let k : Z ⟶ S.X₂ := H.map m ≫ (ε.app S.X₂).hom
  have hfg : H.map f ≫ H.map g = 0 := by
    rw [← H.map_comp]
    exact (congrArg H.map (comp_distTriang_mor_zero₁₂ T hT)).trans (H.map_zero _ _)
  have hj : j ≫ q = 0 := by simp [j, q, reassoc_of% hfg]
  have hf : Mono (H.map f) := by
    apply (HomologySequence.mono_homologyMap_mor₁_iff T hT (-1) 0).2
    exact (isZero_of_isGE (F.obj S.X₃) 0 (-1) (by decide)).eq_of_src _ _
  have hg : Epi (H.map g) := by
    apply (HomologySequence.epi_homologyMap_mor₂_iff T hT 0 1).2
    exact (isZero_of_isLE (F.obj X) 0 1 (by decide)).eq_of_tgt _ _
  let U := ShortComplex.mk (H.map f) (H.map g) hfg
  have hU : U.ShortExact := ShortComplex.ShortExact.mk' (HomologySequence.exact₂ T hT 0) hf hg
  let V := ShortComplex.mk j q hj
  have htop : V.ShortExact := by
    refine ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := U) (S₂ := V) (ε.app X) (Iso.refl Z) (ε.app S.X₃) ?_ ?_) hU
    · change (ε.app X).hom ≫ (ε.app X).inv ≫ H.map f = H.map f ≫ 𝟙 (H.obj M)
      rw [Iso.hom_inv_id_assoc, comp_id]
    · change 𝟙 (H.obj M) ≫ (H.map g ≫ (ε.app S.X₃).hom) = H.map g ≫ (ε.app S.X₃).hom
      simp only [id_comp]
  have hε {A B : D} (a : A ⟶ B) :
      H.map (F.map a) ≫ (ε.app B).hom = (ε.app A).hom ≫ a :=
    ε.hom.naturality a
  have w : j ≫ k = p ≫ S.f := by
    change ((ε.app X).inv ≫ H.map f) ≫ H.map m ≫ (ε.app S.X₂).hom = _
    rw [assoc, ← Functor.map_comp_assoc, hm₁, Functor.map_comp, assoc, hε S.f,
      ← assoc (H.map (F.map p)), hε p]
    simp only [assoc, Iso.inv_hom_id_assoc]
  have wq : k ≫ S.g = q := by
    change (H.map m ≫ (ε.app S.X₂).hom) ≫ S.g = H.map g ≫ (ε.app S.X₃).hom
    rw [assoc, ← hε S.g, ← Functor.map_comp_assoc, ← hm₂]
  obtain ⟨hk, hcol, hpush⟩ :=
    OMA.P_mo_393400.column_and_pushout hS hleft htop w wq
  exact ⟨Z, j, q, k, hj, hk, htop, hcol, wq, hpush⟩
