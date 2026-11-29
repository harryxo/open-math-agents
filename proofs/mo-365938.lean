import OMAStatements.S_mo_365938
import Mathlib

open AlgebraicGeometry CategoryTheory Limits TensorProduct

namespace OMA.P_mo_365938

abbrev R := Polynomial ℂ
def T := MvPolynomial Unit ℂ
noncomputable instance : CommRing T := inferInstanceAs (CommRing (MvPolynomial Unit ℂ))
instance : IsDomain T := inferInstanceAs (IsDomain (MvPolynomial Unit ℂ))
noncomputable instance : Algebra ℂ T := inferInstanceAs (Algebra ℂ (MvPolynomial Unit ℂ))
instance : Algebra.FiniteType ℂ T := inferInstanceAs (Algebra.FiniteType ℂ (MvPolynomial Unit ℂ))

noncomputable def y : T := (MvPolynomial.X () : MvPolynomial Unit ℂ)

noncomputable instance algRC : Algebra R ℂ := (Polynomial.evalRingHom (1 : ℂ)).toAlgebra
noncomputable instance algRT : Algebra R T :=
  (Polynomial.eval₂RingHom (algebraMap ℂ T) (y ^ 2)).toAlgebra

lemma not_conn {A : Type} [CommRing A] (e : A) (he : IsIdempotentElem e) (h0 : e ≠ 0)
    (h1 : e ≠ 1) : ¬ ConnectedSpace (PrimeSpectrum A) := by
  intro hc
  have hcl : IsClopen ((PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A))) :=
    (PrimeSpectrum.isIdempotentElemEquivClopens ⟨e, he⟩).isClopen
  rcases isClopen_iff.mp hcl with h | h
  · apply h0
    have hb : PrimeSpectrum.basicOpen e = ⊥ := by
      ext x; simp [h]
    have := (PrimeSpectrum.basicOpen_eq_bot_iff e).mp hb
    exact IsIdempotentElem.eq_zero_of_isNilpotent he this
  · apply h1
    have hb : PrimeSpectrum.basicOpen (1 - e) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx'
      rw [PrimeSpectrum.mem_basicOpen] at hx'
      have hx : x ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) := by simp [h]
      rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hx
      have h0' : e * (1 - e) ∈ x.asIdeal := by
        rw [mul_sub, mul_one, he.eq, sub_self]; exact x.asIdeal.zero_mem
      exact absurd ((x.isPrime.mem_or_mem h0').resolve_left hx) hx'
    have := (PrimeSpectrum.basicOpen_eq_bot_iff (1 - e)).mp hb
    have h2 := IsIdempotentElem.eq_zero_of_isNilpotent he.one_sub this
    exact (sub_eq_zero.mp h2).symm

noncomputable def evr (c : ℂ) : T →+* ℂ :=
  (MvPolynomial.aeval (fun _ => c) : MvPolynomial Unit ℂ →ₐ[ℂ] ℂ).toRingHom

lemma evr_y (c : ℂ) : evr c y = c := by
  simp only [evr, y]
  exact MvPolynomial.eval_X (f := fun _ : Unit => c) ()

lemma evr_alg (c : ℂ) (a : ℂ) : evr c (algebraMap ℂ T a) = a := by
  show (MvPolynomial.aeval (fun _ => c) : MvPolynomial Unit ℂ →ₐ[ℂ] ℂ) (algebraMap ℂ (MvPolynomial Unit ℂ) a) = a
  simp

noncomputable def ev (c : ℂ) (hc : c ^ 2 = 1) : T →ₐ[R] ℂ :=
  { evr c with
    commutes' := by
      intro r
      simp only [RingHom.algebraMap_toAlgebra]
      induction r using Polynomial.induction_on with
      | C a => simp [evr_alg]
      | add p q hp hq => simp_all
      | monomial n a _ => simp [evr_alg, evr_y, hc] }

noncomputable def psi (c : ℂ) (hc : c ^ 2 = 1) : (ℂ ⊗[R] T) →ₐ[R] ℂ :=
  Algebra.TensorProduct.lift (AlgHom.id R ℂ) (ev c hc) (fun _ _ => Commute.all _ _)

lemma psi_tmul (c : ℂ) (hc : c ^ 2 = 1) (a : ℂ) (t : T) :
    psi c hc (a ⊗ₜ t) = a * evr c t := by
  simp [psi, ev]

lemma hu : ((1 : ℂ) ⊗ₜ[R] y) * ((1 : ℂ) ⊗ₜ[R] y) = 1 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have : y * y = algebraMap R T Polynomial.X := by
    simp [RingHom.algebraMap_toAlgebra, pow_two]
  rw [this, ← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
  simp [RingHom.algebraMap_toAlgebra]
  rfl

lemma hc2 : 2 * ((1 / 2 : ℂ) ⊗ₜ[R] (1 : T)) = 1 := by
  rw [two_mul, ← add_tmul]
  norm_num
  rfl

noncomputable def e : ℂ ⊗[R] T := ((1 / 2 : ℂ) ⊗ₜ[R] (1 : T)) * (1 + (1 : ℂ) ⊗ₜ[R] y)

lemma e_idem : IsIdempotentElem e := by
  unfold IsIdempotentElem e
  linear_combination ((1 / 2 : ℂ) ⊗ₜ[R] (1 : T)) ^ 2 * hu +
    ((1 / 2 : ℂ) ⊗ₜ[R] (1 : T)) * (1 + (1 : ℂ) ⊗ₜ[R] y) * hc2

lemma psi_e (c : ℂ) (hc : c ^ 2 = 1) : psi c hc e = (1 / 2) * (1 + c) := by
  simp only [e, map_mul, map_add, map_one, psi_tmul, evr_y, map_one, one_mul, mul_one]

lemma e_ne_zero : e ≠ 0 := by
  intro h
  have := psi_e 1 (by norm_num)
  rw [h, map_zero] at this
  norm_num at this

lemma e_ne_one : e ≠ 1 := by
  intro h
  have := psi_e (-1) (by norm_num)
  rw [h, map_one] at this
  norm_num at this

lemma lft_alg {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

end OMA.P_mo_365938

open OMA.P_mo_365938 in
theorem OMA.solution : type_of% @OMA.S_mo_365938.main := by
  intro H
  have hf : Spec.map (CommRingCat.ofHom (algebraMap R ℂ)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    simp [RingHom.algebraMap_toAlgebra]
  have hg : Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ T)) := by
    rw [← Spec.map_comp]
    congr 1
    ext a
    simp [RingHom.algebraMap_toAlgebra]
  have hc := H (Spec (CommRingCat.of ℂ)) (Spec (CommRingCat.of T)) (Spec (CommRingCat.of R))
    (𝟙 _) (Spec.map (CommRingCat.ofHom (algebraMap ℂ T)))
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
    inferInstance inferInstance inferInstance inferInstance inferInstance
    lft_alg inferInstance inferInstance inferInstance inferInstance
    lft_alg inferInstance inferInstance inferInstance inferInstance
    _ _ hf hg
  have hc2 : ConnectedSpace (Spec (CommRingCat.of (ℂ ⊗[R] T))) :=
    (Scheme.homeoOfIso (pullbackSpecIso R ℂ T)).surjective.connectedSpace
      (Scheme.homeoOfIso (pullbackSpecIso R ℂ T)).continuous
  exact not_conn (A := ℂ ⊗[R] T) e e_idem e_ne_zero e_ne_one hc2
