import OMAStatements.S_mo_395170
import Mathlib

namespace OMA.P_mo_395170

open OMA.S_mo_395170
open Monoid.Coprod
open scoped commutatorElement

noncomputable section

private abbrev IntegerGroup := Multiplicative ℤ

private abbrev Wreath (p : ℕ) := RegularWreathProduct IntegerGroup (Cyclic p)

private abbrev project (p : ℕ) : Complement p →* LinkGroup p :=
  QuotientGroup.mk' (relationSubgroup p)

private def base {D C : Type*} [Group D] [Group C] :
    (C → D) →* RegularWreathProduct D C where
  toFun f := ⟨f, 1⟩
  map_one' := rfl
  map_mul' f g := by
    apply RegularWreathProduct.ext <;> simp

private def shift {D C : Type*} [Group D] [Group C] (c : C) : (C → D) →* (C → D) where
  toFun f j := f (c⁻¹ * j)
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem conj_base {D C : Type*} [Group D] [Group C] (c : C) (f : C → D) :
    RegularWreathProduct.inl c * base f * (RegularWreathProduct.inl c)⁻¹ =
      base (shift c f) := by
  apply RegularWreathProduct.ext
  · funext j
    simp [base, shift]
  · simp [base]

private theorem shift_single {D C : Type*} [Group D] [Group C] [DecidableEq C]
    (c i : C) (z : D) :
    shift c (Pi.mulSingle i z) = Pi.mulSingle (c * i) z := by
  funext j
  change (Pi.mulSingle i z : C → D) (c⁻¹ * j) = (Pi.mulSingle (c * i) z : C → D) j
  by_cases h : j = c * i
  · subst j
    simp
  · have h' : c⁻¹ * j ≠ i := fun he => h (by simpa using congrArg (c * ·) he)
    simp [h, h']

private theorem commute_of_right_one {D C : Type*} [CommGroup D] [Group C]
    (x y : RegularWreathProduct D C) (hx : x.right = 1) (hy : y.right = 1) :
    Commute x y := by
  obtain ⟨f, c⟩ := x
  obtain ⟨g, d⟩ := y
  change c = 1 at hx
  change d = 1 at hy
  subst c d
  change base f * base g = base g * base f
  rw [← map_mul, ← map_mul, mul_comm f g]

private def encode (p : ℕ) : Complement p →* Wreath p :=
  lift (base.comp (MonoidHom.mulSingle (fun _ : Cyclic p => IntegerGroup) 1))
    RegularWreathProduct.inl

private theorem encode_right (p : ℕ) (g : Complement p) :
    (encode p g).right = filling p g := by
  have h : RegularWreathProduct.rightHom.comp (encode p) = filling p := by
    apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext
      intro z
      rfl
    · apply MonoidHom.ext
      intro c
      rfl
  exact DFunLike.congr_fun h g

private def encodeLink (p : ℕ) : LinkGroup p →* Wreath p :=
  QuotientGroup.lift _ (encode p) (Subgroup.commutator_le.mpr fun a ha b hb => by
    apply MonoidHom.mem_ker.mpr
    rw [map_commutatorElement]
    exact (commute_of_right_one _ _
      ((encode_right p a).trans (MonoidHom.mem_ker.mp ha))
      ((encode_right p b).trans (MonoidHom.mem_ker.mp hb))).commutator_eq)

private def meridian (p : ℕ) (c : Cyclic p) : IntegerGroup →* Complement p :=
  (MulAut.conj (inr c)).toMonoidHom.comp inl

private theorem meridian_mem (p : ℕ) (c : Cyclic p) (z : IntegerGroup) :
    meridian p c z ∈ (filling p).ker := by
  change filling p (inr c * inl z * (inr c)⁻¹) = 1
  simp

private def quotientMeridian (p : ℕ) (c : Cyclic p) : IntegerGroup →* LinkGroup p :=
  (project p).comp (meridian p c)

private theorem quotientMeridian_commute (p : ℕ) (c d : Cyclic p) (z w : IntegerGroup) :
    Commute (quotientMeridian p c z) (quotientMeridian p d w) := by
  apply commutatorElement_eq_one_iff_commute.mp
  change ⁅project p (meridian p c z), project p (meridian p d w)⁆ = 1
  rw [← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.commutator_mem_commutator (meridian_mem p c z) (meridian_mem p d w))

-- The cyclically indexed conjugates commute after taking the quotient.
private def decodeBase (p : ℕ) [NeZero p] : (Cyclic p → IntegerGroup) →* LinkGroup p :=
  MonoidHom.noncommPiCoprod (quotientMeridian p) (fun {c d} _ z w =>
    quotientMeridian_commute p c d z w)

private theorem decodeBase_single (p : ℕ) [NeZero p] (c : Cyclic p) (z : IntegerGroup) :
    decodeBase p (Pi.mulSingle c z) = quotientMeridian p c z :=
  MonoidHom.noncommPiCoprod_mulSingle _ _ _

private def decodeCyclic (p : ℕ) : Cyclic p →* LinkGroup p := (project p).comp inr

private theorem decodeBase_shift (p : ℕ) [NeZero p] (c : Cyclic p)
    (f : Cyclic p → IntegerGroup) :
    decodeBase p (shift c f) = decodeCyclic p c * decodeBase p f * (decodeCyclic p c)⁻¹ := by
  have h : (decodeBase p).comp (shift c) =
      (MulAut.conj (decodeCyclic p c)).toMonoidHom.comp (decodeBase p) := by
    apply MonoidHom.pi_ext
    intro i z
    change decodeBase p (shift c (Pi.mulSingle i z)) =
      decodeCyclic p c * decodeBase p (Pi.mulSingle i z) * (decodeCyclic p c)⁻¹
    rw [shift_single, decodeBase_single, decodeBase_single]
    change project p (inr (c * i) * inl z * (inr (c * i))⁻¹) =
      project p (inr c) * project p (inr i * inl z * (inr i)⁻¹) * (project p (inr c))⁻¹
    simp only [map_mul, map_inv]
    group
  exact DFunLike.congr_fun h f

private def decode (p : ℕ) [NeZero p] : Wreath p →* LinkGroup p where
  toFun w := decodeBase p w.left * decodeCyclic p w.right
  map_one' := by simp
  map_mul' x y := by
    change decodeBase p (x.left * shift x.right y.left) * decodeCyclic p (x.right * y.right) =
      (decodeBase p x.left * decodeCyclic p x.right) *
        (decodeBase p y.left * decodeCyclic p y.right)
    rw [map_mul, decodeBase_shift, map_mul]
    group

private theorem encodeLink_meridian (p : ℕ) (i : Cyclic p) (z : IntegerGroup) :
    encodeLink p (quotientMeridian p i z) = base (Pi.mulSingle i z) := by
  change encode p (inr i * inl z * (inr i)⁻¹) = base (Pi.mulSingle i z)
  simp only [map_mul, map_inv, encode, lift_apply_inr, lift_apply_inl,
    MonoidHom.comp_apply, MonoidHom.mulSingle_apply]
  rw [conj_base, shift_single, mul_one]

private theorem encodeLink_decodeBase (p : ℕ) [NeZero p] (f : Cyclic p → IntegerGroup) :
    encodeLink p (decodeBase p f) = base f := by
  have h : (encodeLink p).comp (decodeBase p) = base := by
    apply MonoidHom.pi_ext
    intro i z
    change encodeLink p (decodeBase p (Pi.mulSingle i z)) = base (Pi.mulSingle i z)
    rw [decodeBase_single, encodeLink_meridian]
  exact DFunLike.congr_fun h f

private theorem encodeLink_decodeCyclic (p : ℕ) (c : Cyclic p) :
    encodeLink p (decodeCyclic p c) = RegularWreathProduct.inl c := rfl

private theorem decode_encodeLink (p : ℕ) [NeZero p] (x : LinkGroup p) :
    decode p (encodeLink p x) = x := by
  have h : ((decode p).comp (encodeLink p)).comp (project p) = project p := by
    apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext
      intro z
      change decodeBase p (Pi.mulSingle 1 z) * decodeCyclic p 1 = project p (inl z)
      rw [decodeBase_single, map_one, mul_one]
      change project p (inr 1 * inl z * (inr 1)⁻¹) = project p (inl z)
      simp
    · apply MonoidHom.ext
      intro c
      change decodeBase p 1 * decodeCyclic p c = project p (inr c)
      rw [map_one, one_mul]
      rfl
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (relationSubgroup p) x
  exact DFunLike.congr_fun h g

private def linkEquiv (p : ℕ) [NeZero p] : LinkGroup p ≃* Wreath p where
  toFun := encodeLink p
  invFun := decode p
  left_inv := decode_encodeLink p
  right_inv w := by
    change encodeLink p (decodeBase p w.left * decodeCyclic p w.right) = w
    rw [map_mul, encodeLink_decodeBase, encodeLink_decodeCyclic]
    apply RegularWreathProduct.ext <;> simp [base, Pi.one_def]
  map_mul' := (encodeLink p).map_mul


private theorem wreath_commutator_right {D C : Type*} [Group D] [CommGroup C]
    (x y : RegularWreathProduct D C) : (⁅x, y⁆ : RegularWreathProduct D C).right = 1 := by
  change RegularWreathProduct.rightHom ⁅x, y⁆ = 1
  rw [map_commutatorElement]
  exact (Commute.all _ _).commutator_eq

private theorem wreath_commutators_commute {D C : Type*} [CommGroup D] [CommGroup C]
    (a b c d : RegularWreathProduct D C) : ⁅⁅a, b⁆, ⁅c, d⁆⁆ = 1 :=
  (commute_of_right_one _ _ (wreath_commutator_right a b)
    (wreath_commutator_right c d)).commutator_eq

private def permA : Equiv.Perm (Fin 4) := Equiv.swap 0 1

private def permB : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

set_option maxRecDepth 4096 in
private theorem perm_commutators_ne_one : ⁅⁅permA, permB⁆, ⁅permA, permB⁻¹⁆⁆ ≠ 1 := by
  intro he
  have h := congrArg (fun σ : Equiv.Perm (Fin 4) => σ 0) he
  have hd : (⁅⁅permA, permB⁆, ⁅permA, permB⁻¹⁆⁆ : Equiv.Perm (Fin 4)) 0 ≠
      (1 : Equiv.Perm (Fin 4)) 0 := by decide
  exact hd h

private theorem complement_commutators_ne_one (p : ℕ) (hp : p ≠ 1) :
    ∃ a b : Complement p, ⁅⁅a, b⁆, ⁅a, b⁻¹⁆⁆ ≠ 1 := by
  let : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp
  let c : Cyclic p := Multiplicative.ofAdd (1 : ZMod p)
  have hc : c ≠ 1 := by
    intro h
    exact one_ne_zero (show (1 : ZMod p) = 0 from h)
  have hc' : c⁻¹ ≠ 1 := by simpa using hc
  -- The meridian and its conjugate evaluate to the chosen permutations at coordinate one.
  let f : Cyclic p → Equiv.Perm (Fin 4) := fun j =>
    if j = 1 then permA else if j = c⁻¹ then permB else 1
  let target := RegularWreathProduct (Equiv.Perm (Fin 4)) (Cyclic p)
  let test : Complement p →* target :=
    lift (zpowersHom _ (base f)) RegularWreathProduct.inl
  let a : Complement p := inl (Multiplicative.ofAdd (1 : ℤ))
  let b : Complement p := inr c * a * (inr c)⁻¹
  have ha : test a = base f := by
    change base f ^ (1 : ℤ) = base f
    simp
  have hb : test b = base (shift c f) := by
    change test (inr c * a * (inr c)⁻¹) = _
    simp only [map_mul, map_inv, ha]
    exact conj_base c f
  have hA : f 1 = permA := by simp [f]
  have hB : (shift c f) 1 = permB := by
    change f (c⁻¹ * 1) = permB
    rw [mul_one]
    simp [f, hc']
  refine ⟨a, b, fun h => perm_commutators_ne_one ?_⟩
  have he := congrArg test h
  simp only [map_commutatorElement, map_inv, map_one, ha, hb] at he
  have hbase : base (⁅⁅f, shift c f⁆, ⁅f, (shift c f)⁻¹⁆⁆) = 1 := by
    simpa only [map_commutatorElement, map_inv] using he
  have hcoord := congrArg (fun w : target => w.left 1) hbase
  change ⁅⁅f 1, (shift c f) 1⁆, ⁅f 1, ((shift c f) 1)⁻¹⁆⁆ = 1 at hcoord
  simpa only [hA, hB] using hcoord

private def complementOneEquiv : Complement 1 ≃* IntegerGroup :=
  (MulEquiv.coprodCongr (MulEquiv.refl _) (show Cyclic 1 ≃* PUnit.{1} from
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => rfl })).trans (MulEquiv.coprodPUnit _)

private def wreathOneEquiv : Wreath 1 ≃* IntegerGroup where
  toFun w := w.left 1
  invFun z := base (fun _ : Cyclic 1 => z)
  left_inv w := by
    apply RegularWreathProduct.ext
    · funext j
      exact congrArg w.left (Subsingleton.elim 1 j)
    · exact Subsingleton.elim _ _
  right_inv _ := rfl
  map_mul' x y := by
    change x.left 1 * y.left (x.right⁻¹ * 1) = x.left 1 * y.left 1
    rw [Subsingleton.elim (x.right⁻¹ * 1) 1]

end

end OMA.P_mo_395170

open OMA.P_mo_395170 in
theorem OMA.solution : type_of% @OMA.S_mo_395170.main := by
  intro p hp
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  refine ⟨⟨linkEquiv p⟩, ?_⟩
  constructor
  · rintro ⟨e⟩
    by_contra hn
    obtain ⟨a, b, h⟩ := complement_commutators_ne_one p hn
    apply h
    let intoWreath := e.symm.trans (linkEquiv p)
    apply intoWreath.injective
    simp only [map_commutatorElement, map_inv, map_one]
    exact wreath_commutators_commute _ _ _ _
  · rintro rfl
    exact ⟨((linkEquiv 1).trans wreathOneEquiv).trans complementOneEquiv.symm⟩
