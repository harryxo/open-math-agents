import OMAStatements.S_mo_405665
import Mathlib

open CategoryTheory Category Limits Preadditive CochainComplex.HomComplex

namespace OMA.P_mo_405665

open OMA.S_mo_405665

universe u

variable {k : Type u} [Field k]

private abbrev Complex (k : Type u) [Field k] := CochainComplex (ModuleCat.{u} k) ℤ

private theorem innerInverse {A B : ModuleCat.{u} k} (f : A ⟶ B) :
    ∃ t : B ⟶ A, f ≫ t ≫ f = f := by
  obtain ⟨s, hs⟩ := f.hom.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict f.hom)
  let r := (LinearMap.range f.hom).subtype.leftInverse
  have hr := LinearMap.leftInverse_apply_of_inj (LinearMap.range f.hom).ker_subtype
  refine ⟨ModuleCat.ofHom (s.comp r), ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  change f.hom (s (r (f.hom x))) = f.hom x
  rw [show r (f.hom x) = f.hom.rangeRestrict x from hr (f.hom.rangeRestrict x)]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.hom.rangeRestrict x))

/-- Split the middle term using a kernel projection and a lift of incoming boundaries. -/
private theorem splitMiddle (S : ShortComplex (ModuleCat.{u} k))
    (a : S.X₂ ⟶ S.X₁) (b : S.X₃ ⟶ S.X₂)
    (ha : S.f ≫ a ≫ S.f = S.f) (hb : S.g ≫ b ≫ S.g = S.g) :
    ∃ (p : S.X₂ ⟶ S.homology) (j : S.homology ⟶ S.X₂),
      S.f ≫ p = 0 ∧ j ≫ S.g = 0 ∧ j ≫ p = 𝟙 _ ∧
      p ≫ j = 𝟙 _ - S.g ≫ b - (𝟙 _ - S.g ≫ b) ≫ a ≫ S.f := by
  let q : S.X₂ ⟶ S.X₂ := 𝟙 _ - S.g ≫ b
  have hqg : q ≫ S.g = 0 := by simp [q, sub_comp, assoc, hb]
  have hfq : S.f ≫ q = S.f := by simp [q, comp_sub]
  have hiq : S.iCycles ≫ q = S.iCycles := by simp [q, comp_sub]
  let l := S.liftCycles q hqg
  have hl : l ≫ S.iCycles = q := S.liftCycles_i q hqg
  have hil : S.iCycles ≫ l = 𝟙 _ := by
    rw [← cancel_mono S.iCycles, id_comp, assoc, hl, hiq]
  have hfl : S.f ≫ l = S.toCycles := by
    rw [← cancel_mono S.iCycles, assoc, hl, S.toCycles_i, hfq]
  let m : S.cycles ⟶ S.X₂ := S.iCycles - S.iCycles ≫ a ≫ S.f
  have hm : S.toCycles ≫ m = 0 := by
    dsimp only [m]
    rw [comp_sub, S.toCycles_i, S.toCycles_i_assoc, ha, sub_self]
  have hmg : m ≫ S.g = 0 := by simp [m, sub_comp, assoc]
  let j := S.descHomology m hm
  have hj : S.homologyπ ≫ j = m := S.π_descHomology _ _
  refine ⟨l ≫ S.homologyπ, j, ?_, ?_, ?_, ?_⟩
  · rw [← assoc, hfl, S.toCycles_comp_homologyπ]
  · rw [← cancel_epi S.homologyπ, ← assoc, hj, hmg, comp_zero]
  · rw [← cancel_epi S.homologyπ, ← assoc, hj, comp_id]
    change (S.iCycles - S.iCycles ≫ a ≫ S.f) ≫ l ≫ S.homologyπ = _
    have hfπ : S.f ≫ l ≫ S.homologyπ = 0 := by
      rw [← assoc, hfl, S.toCycles_comp_homologyπ]
    rw [sub_comp, ← assoc S.iCycles l, hil, id_comp]
    simp only [assoc, hfπ, comp_zero, sub_zero]
  · rw [assoc, hj]
    change l ≫ (S.iCycles - S.iCycles ≫ a ≫ S.f) = _
    rw [comp_sub, ← assoc, hl]

private noncomputable def homologyComplex (X : Complex k) : Complex k where
  X i := X.homology i
  d _ _ := 0

private noncomputable def splitComplex (X : Complex k) :
    HomotopyEquiv X (homologyComplex X) := by
  classical
  choose t ht using fun i j => innerInverse (X.d i j)
  have hsplit (i : ℤ) :=
    splitMiddle (X.sc i) (t ((ComplexShape.up ℤ).prev i) i)
      (t i ((ComplexShape.up ℤ).next i))
      (ht ((ComplexShape.up ℤ).prev i) i) (ht i ((ComplexShape.up ℤ).next i))
  choose p j hp hj hjp hpj using hsplit
  let proj : X ⟶ homologyComplex X :=
    { f := p
      comm' := by
        intro i q hiq
        obtain rfl := (ComplexShape.up ℤ).prev_eq' hiq
        change p _ ≫ (0 : X.homology _ ⟶ X.homology q) = _
        exact Limits.comp_zero.trans (hp q).symm }
  let incl : homologyComplex X ⟶ X :=
    { f := j
      comm' := by
        intro i q hiq
        obtain rfl := (ComplexShape.up ℤ).next_eq' hiq
        change _ = (0 : X.homology i ⟶ X.homology _) ≫ j _
        exact (hj i).trans Limits.zero_comp.symm }
  let q (i : ℤ) : X.X i ⟶ X.X i :=
    𝟙 _ - X.d i ((ComplexShape.up ℤ).next i) ≫ t i ((ComplexShape.up ℤ).next i)
  have hdq (i j : ℤ) : X.d i j ≫ q j = X.d i j := by
    simp [q, comp_sub]
  refine ⟨proj, incl, ?_, Homotopy.ofEq ?_⟩
  · refine
      { hom := fun i j => if (ComplexShape.up ℤ).Rel j i then -(q i ≫ t j i) else 0
        zero := fun i q h => if_neg h
        comm := ?_ }
    intro i
    have hnext : (ComplexShape.up ℤ).Rel i (i + 1) := by simp
    have hprev : (ComplexShape.up ℤ).Rel (i - 1) i := by simp
    rw [dNext_eq _ hnext, prevD_eq _ hprev]
    simp only [if_pos hnext, if_pos hprev, comp_neg, neg_comp]
    change p i ≫ j i = -(X.d i (i + 1) ≫ q (i + 1) ≫ t i (i + 1)) +
      -((q i ≫ t (i - 1) i) ≫ X.d (i - 1) i) + 𝟙 _
    rw [← assoc (X.d i (i + 1)), hdq, hpj i]
    have hn := (ComplexShape.up ℤ).next_eq' hnext
    have hp' := (ComplexShape.up ℤ).prev_eq' hprev
    change q i - q i ≫ t _ i ≫ X.d _ i = _
    rw [hp', assoc]
    change (𝟙 (X.X i) - X.d i _ ≫ t i _) - _ = _
    rw [hn]
    abel
  · apply HomologicalComplex.Hom.ext
    funext i
    exact hjp i

variable {A A' A'' B B' B'' : Complex k}

private def preLinear {a n m : ℤ} (f : Cochain A' A a) (h : a + n = m) :
    Cochain A B n →ₗ[k] Cochain A' B m where
  toFun z := f.comp z h
  map_add' x y := f.comp_add x y h
  map_smul' c x := f.comp_smul c x h

private def postLinear {a n m : ℤ} (g : Cochain B B' a) (h : n + a = m) :
    Cochain A B n →ₗ[k] Cochain A B' m where
  toFun z := z.comp g h
  map_add' x y := x.add_comp y g h
  map_smul' c x := x.smul_comp c g h

private noncomputable def pre (f : A' ⟶ A) (B : Complex k) :
    linearHomComplex A B ⟶ linearHomComplex A' B where
  f n := ModuleCat.ofHom (preLinear (Cochain.ofHom f) (zero_add n))
  comm' _ m _ := ModuleCat.hom_ext <| LinearMap.ext fun z => δ_ofHom_comp f z m

private noncomputable def post (A : Complex k) (g : B ⟶ B') :
    linearHomComplex A B ⟶ linearHomComplex A B' where
  f n := ModuleCat.ofHom (postLinear (Cochain.ofHom g) (add_zero n))
  comm' _ m _ := ModuleCat.hom_ext <| LinearMap.ext fun z => δ_comp_ofHom z g m

private theorem pre_comp (f : A'' ⟶ A') (g : A' ⟶ A) :
    pre g B ≫ pre f B = pre (f ≫ g) B := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change Cochain A B n at z
  change (Cochain.ofHom f).comp ((Cochain.ofHom g).comp z (zero_add n)) (zero_add n) =
    (Cochain.ofHom (f ≫ g)).comp z (zero_add n)
  rw [Cochain.ofHom_comp]
  exact (Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom f) (Cochain.ofHom g) z
    (zero_add n)).symm

private theorem post_comp (f : B ⟶ B') (g : B' ⟶ B'') :
    post A f ≫ post A g = post A (f ≫ g) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change Cochain A B n at z
  change (z.comp (Cochain.ofHom f) (add_zero n)).comp (Cochain.ofHom g) (add_zero n) =
    z.comp (Cochain.ofHom (f ≫ g)) (add_zero n)
  rw [Cochain.ofHom_comp]
  exact Cochain.comp_assoc_of_third_is_zero_cochain z (Cochain.ofHom f) (Cochain.ofHom g) (add_zero n)

private theorem pre_id (A B : Complex k) : pre (𝟙 A) B = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact ModuleCat.hom_ext <| LinearMap.ext fun z => Cochain.id_comp z

private theorem post_id (A B : Complex k) : post A (𝟙 B) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact ModuleCat.hom_ext <| LinearMap.ext fun z => Cochain.comp_id z

private noncomputable def preHomotopy {f g : A' ⟶ A} (h : Homotopy f g) (B : Complex k) :
    Homotopy (pre f B) (pre g B) := by
  let hC := Cochain.ofHomotopy h
  let step (n m : ℤ) (e : m + 1 = n) :
      (linearHomComplex A B).X n ⟶ (linearHomComplex A' B).X m :=
    ModuleCat.ofHom (n.negOnePow • preLinear hC (show (-1 : ℤ) + n = m by omega))
  refine
    { hom := fun n m => if e : m + 1 = n then step n m e else 0
      zero := fun n m e => dif_neg e
      comm := ?_ }
  intro n
  have hn : (ComplexShape.up ℤ).Rel n (n + 1) := by simp
  have hp : (ComplexShape.up ℤ).Rel (n - 1) n := by simp
  rw [dNext_eq _ hn, prevD_eq _ hp]
  simp only [dif_pos (show n - 1 + 1 = n by omega), dite_true]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change Cochain A B n at z
  change (Cochain.ofHom f).comp z (zero_add n) =
    (n + 1).negOnePow • hC.comp (δ n (n + 1) z) (by omega) +
    δ (n - 1) n (n.negOnePow • hC.comp z (by omega)) +
    (Cochain.ofHom g).comp z (zero_add n)
  have eq := δ_comp hC z (show (-1 : ℤ) + n = n - 1 by omega)
    0 (n + 1) n (by omega) (by omega) rfl
  rw [δ_units_smul, eq]
  simp only [Int.negOnePow_succ, Units.neg_smul, smul_add, smul_smul, Int.units_mul_self,
    one_smul, show δ (-1) 0 hC = Cochain.ofHom f - Cochain.ofHom g from δ_ofHomotopy h,
    Cochain.sub_comp]
  abel

private noncomputable def postHomotopy (A : Complex k) {f g : B ⟶ B'} (h : Homotopy f g) :
    Homotopy (post A f) (post A g) := by
  let hC := Cochain.ofHomotopy h
  let step (n m : ℤ) (e : m + 1 = n) :
      (linearHomComplex A B).X n ⟶ (linearHomComplex A B').X m :=
    ModuleCat.ofHom (postLinear hC (show n + (-1 : ℤ) = m by omega))
  refine
    { hom := fun n m => if e : m + 1 = n then step n m e else 0
      zero := fun n m e => dif_neg e
      comm := ?_ }
  intro n
  have hn : (ComplexShape.up ℤ).Rel n (n + 1) := by simp
  have hp : (ComplexShape.up ℤ).Rel (n - 1) n := by simp
  rw [dNext_eq _ hn, prevD_eq _ hp]
  simp only [dif_pos (show n - 1 + 1 = n by omega), dite_true]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change Cochain A B n at z
  change z.comp (Cochain.ofHom f) (add_zero n) =
    (δ n (n + 1) z).comp hC (by omega) +
    δ (n - 1) n (z.comp hC (by omega)) +
    z.comp (Cochain.ofHom g) (add_zero n)
  have eq := δ_comp z hC (show n + (-1 : ℤ) = n - 1 by omega)
    (n + 1) 0 n (by omega) rfl (by omega)
  rw [eq]
  simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
    show δ (-1) 0 hC = Cochain.ofHom f - Cochain.ofHom g from δ_ofHomotopy h,
    Cochain.comp_sub]
  abel

private noncomputable def preEquiv (e : HomotopyEquiv A A') (B : Complex k) :
    HomotopyEquiv (linearHomComplex A B) (linearHomComplex A' B) where
  hom := pre e.inv B
  inv := pre e.hom B
  homotopyHomInvId := by
    rw [pre_comp, ← pre_id A B]
    exact preHomotopy e.homotopyHomInvId B
  homotopyInvHomId := by
    rw [pre_comp, ← pre_id A' B]
    exact preHomotopy e.homotopyInvHomId B

private noncomputable def postEquiv (A : Complex k) (e : HomotopyEquiv B B') :
    HomotopyEquiv (linearHomComplex A B) (linearHomComplex A B') where
  hom := post A e.hom
  inv := post A e.inv
  homotopyHomInvId := by
    rw [post_comp, ← post_id A B]
    exact postHomotopy A e.homotopyHomInvId
  homotopyInvHomId := by
    rw [post_comp, ← post_id A B']
    exact postHomotopy A e.homotopyInvHomId

private theorem homologyHomDifferential (X Y : Complex k) (n m : ℤ) :
    (linearHomComplex (homologyComplex X) (homologyComplex Y)).d n m = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change δ n m z = 0
  apply Cochain.ext
  intro p q hpq
  change (δ n m z).v p q hpq = (0 : (homologyComplex X).X p ⟶ (homologyComplex Y).X q)
  simp only [δ, Cochain.mk_v, homologyComplex, comp_zero, zero_comp]
  change (0 : X.homology p ⟶ Y.homology q) + m.negOnePow • 0 = 0
  simp

private noncomputable def cochainProductEquiv (X Y : Complex k) (n : ℤ) :
    Cochain (homologyComplex X) (homologyComplex Y) n ≃ₗ[k]
      (∀ i : ℤ, (X.homology i) →ₗ[k] (Y.homology (i + n))) where
  toFun z i := (z.v i (i + n) rfl).hom
  invFun f := Cochain.mk fun i j h => h ▸ ModuleCat.ofHom (f i)
  left_inv z := by
    apply Cochain.ext
    intro i j h
    obtain rfl := h
    rfl
  right_inv f := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem answer (X Y : Complex k) (n : ℤ) :
    Nonempty (((linearHomComplex X Y).homology n) ≃ₗ[k]
      (∀ i : ℤ, (X.homology i) →ₗ[k] (Y.homology (i + n)))) := by
  let e := (preEquiv (splitComplex X) Y).trans (postEquiv (homologyComplex X) (splitComplex Y))
  let L := linearHomComplex (homologyComplex X) (homologyComplex Y)
  let S := L.sc n
  have hf : S.f = 0 := homologyHomDifferential X Y _ _
  have hg : S.g = 0 := homologyHomDifferential X Y _ _
  let i : L.homology n ≅ L.X n := (ShortComplex.HomologyData.ofZeros S hf hg).left.homologyIso
  exact ⟨(e.toHomologyIso n ≪≫ i).toLinearEquiv.trans (cochainProductEquiv X Y n)⟩

end OMA.P_mo_405665

theorem OMA.solution : type_of% @OMA.S_mo_405665.main := by
  intro k _ X Y n
  exact OMA.P_mo_405665.answer X Y n
